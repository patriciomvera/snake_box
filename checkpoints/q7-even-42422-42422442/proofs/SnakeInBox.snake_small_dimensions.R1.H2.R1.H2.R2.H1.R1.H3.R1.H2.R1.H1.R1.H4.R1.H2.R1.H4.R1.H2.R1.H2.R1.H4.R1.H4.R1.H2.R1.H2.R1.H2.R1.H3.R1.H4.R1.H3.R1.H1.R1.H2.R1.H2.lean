import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s27425 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (node (lf 8191210140077751713934) (lf 7822284257551779889168) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 614467) (lf 8265096207105371308084) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 8560117987306438590472) (lf 15503777959) (lf 15503777959))) (node (node (lf 9739988966106397196292) (lf 774708756574732316) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3020201997) (lf 7822320290746845429784) (lf 3020201997) (lf 3020201997)) (node (lf 13624729743) (lf 140754333794312) (lf 13624729743) (lf 13624729743)) (node (lf 1103514964915290292) (lf 8560226081394077073430) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671480967) (lf 954858789453594670) (lf 10671480967) (lf 10671480967)) (node (lf 134702322458773) (lf 9371954881531346681884) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101255833) (lf 11141341222) (lf 15101255833) (lf 15101255833)) (node (lf 3219847) (lf 9076734924254977064998) (lf 3219847) (lf 3219847))) (node (node (lf 47830836371463) (lf 1008923970718318659) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548459) (lf 7822239236948668891180) (lf 1548459) (lf 1548459)) (node (lf 15101321425) (lf 1130533261996294212) (lf 15101321425) (lf 15101321425)) (lf 3506497))) (node (node (node (lf 1597579) (lf 783705503086960656) (lf 1597579) (lf 1597579)) (node (lf 12148056197) (lf 7379400274593406222360) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 9371909859828724056118) (lf 1630279) (lf 1630279)) (node (lf 893035) (lf 107761535320076) (lf 893035) (lf 893035))) (node (node (lf 1006739467) (lf 878297595452440606) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 86871887822876) (lf 1433647) (lf 1433647)) (node (lf 14027399313) (lf 1098963530625744908) (lf 14027399313) (lf 14027399313)) (node (lf 16577781943) (lf 107763280150566) (lf 16577781943) (lf 16577781943))) (node (node (lf 114908697059465) (lf 963877534721294388) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407855654) (lf 6715425577628246376478) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765570287955020955674) (lf 2097307) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3244301) (lf 8560226106682844512324) (lf 3244301) (lf 3244301))) (node (node (lf 118208171532423) (lf 5829873768000938803216) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575917) (lf 7896161321232462676012) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 1130537660177088582) (lf 1925351) (lf 1925351)) (lf 3195219))) (node (node (node (lf 10000343173) (lf 702645109250031640) (lf 10000343173) (lf 10000343173)) (node (lf 12282290311) (lf 7084324427007554584600) (lf 12282290311) (lf 12282290311)) (node (lf 44535120437257) (lf 139651399532616) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718439) (lf 135249460641806) (lf 17114718439) (lf 17114718439))) (node (node (lf 95117487743115) (lf 963877533244899358) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154485265) (lf 7084333436405832597532) (lf 3154485265) (lf 3154485265)) (node (lf 12544200348022960848916) (lf 1130531059349127182) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17248985273) (lf 108864805060676) (lf 17248985273) (lf 17248985273))) (node (node (lf 46731190509587) (lf 1008906383028650038) (lf 46731190509587) (lf 46731190509587)) (node (lf 11511056563710617616408) (lf 8265006123018195828766) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510321749) (lf 1130512369261789222) (lf 6510321749) (lf 6510321749)) (node (lf 3490079) (lf 1153051260938453072) (lf 3490079) (lf 3490079))) (node (node (lf 84122774184073) (lf 9371657637358869921808) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592311) (lf 8264961095818015064110) (lf 4362592311) (lf 4362592311)) (node (lf 7315693605) (lf 1130534363923857512) (lf 7315693605) (lf 7315693605)) (lf 3408225))) (node (node (node (lf 4764852231) (lf 10200834072) (lf 4764852231) (lf 4764852231)) (node (lf 127555698213028) (lf 6715425574329711493144) (lf 127555698213028) (lf 127555698213028)) (node (lf 13490495625) (lf 16845438984) (lf 13490495625) (lf 13490495625)) (node (lf 16577896691) (lf 90170020102166) (lf 16577896691) (lf 16577896691))) (node (node (lf 25840603750411) (lf 11544059948) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308953267) (lf 9371765730346996776988) (lf 16308953267) (lf 16308953267)) (node (lf 14430134471) (lf 1071941933398343700) (lf 14430134471) (lf 14430134471)) (node (lf 1720444884563509310) (lf 17181573200) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 117110136316053) (lf 14227767363) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526453) (lf 6715398563727063498796) (lf 12953526453) (lf 12953526453)) (node (lf 1843423) (lf 1130531062167699512) (lf 1843423) (lf 1843423)) (lf 3309875)) (node (node (lf 85837127663780156267462668) (lf 8264925050528321617936) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325175) (lf 8265105211006091182126) (lf 17114325175) (lf 17114325175)) (node (lf 7986815079) (lf 82472499068936) (lf 7986815079) (lf 7986815079)) (lf 3178869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 116557896908816) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 7822284278442500816950) (lf 1663171) (lf 1663171)) (node (lf 1908967) (lf 8560172030501967134728) (lf 1908967) (lf 1908967))) (node (node (lf 9740205143287027277828) (lf 819740898585133084) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 90673421238057828838834188) (lf 123155503644696) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071978771065159878) (lf 738675560435449868) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 69826975162423) (lf 8707908120375079010326) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1187857) (lf 1008901984982138926) (lf 1187857) (lf 1187857)) (node (lf 9002839869819446395028) (lf 7084324430306089467934) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843413) (lf 13154607172) (lf 1843413) (lf 1843413)) (node (lf 3318163) (lf 8560172056890246201400) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279848181766) (lf 1144037461594194016) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564843) (lf 105564659515436) (lf 1564843) (lf 1564843)) (node (lf 17248821469) (lf 1130537660042870852) (lf 17248821469) (lf 17248821469)) (lf 3227973))) (node (node (node (lf 1089541) (lf 864780748316999696) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 9371648634557661675544) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 116561118134336) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307833233580) (lf 129751768203276) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11476770955) (lf 819744752982736926) (lf 11476770955) (lf 11476770955)) (node (lf 7449468967) (lf 6420241642551826022428) (lf 7449468967) (lf 7449468967)) (node (lf 102158438002440724053245970) (lf 10403037198) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140204310192311) (lf 129753513033766) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 936828446616682632) (lf 1008913530995081268) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 100617327796375) (lf 7896017198347805163550) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056413) (lf 882795697320525860) (lf 2056413) (lf 2056413)) (node (lf 3277077) (lf 8560226107782356140102) (lf 3277077) (lf 3277077))) (node (node (lf 7895918115861830975622) (lf 7084252365015470014480) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074909) (lf 9371954890327439704108) (lf 4094074909) (lf 4094074909)) (node (lf 1990891) (lf 140754334302278) (lf 1990891) (lf 1990891)) (lf 3424597))) (node (node (node (lf 11074117765) (lf 774708756306296856) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 7895981166252251250712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 123159664394326) (lf 114912455614661) (lf 114912455614661)) (node (lf 1144045712696983726) (lf 107762072190996) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95118293082253) (lf 1144001175226966046) (lf 95118293082253) (lf 95118293082253)) (node (lf 385041) (lf 7895990175650529263644) (lf 385041) (lf 385041)) (node (lf 14832803989) (lf 1130537656418992142) (lf 14832803989) (lf 14832803989)) (node (lf 17248886969) (lf 135253084520516) (lf 17248886969) (lf 17248886969))) (node (node (lf 29139004465157) (lf 900827140743299136) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288719541) (lf 7896107270340352737310) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820701) (lf 1130531060959739942) (lf 6241820701) (lf 6241820701)) (node (lf 3227941) (lf 1153052362060709992) (lf 3227941) (lf 3227941))) (node (node (lf 12416393353) (lf 7084324422609508073488) (lf 12416393353) (lf 12416393353)) (node (lf 4228309039) (lf 7896071250339426730030) (lf 4228309039) (lf 4228309039)) (node (lf 15906709733) (lf 1071986461069115419) (lf 15906709733) (lf 15906709733)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 954852741401444376) (lf 9597689991) (lf 9597689991)) (node (lf 127555698196616) (lf 7896017195049270280216) (lf 127555698196616) (lf 127555698196616)) (node (lf 1663051) (lf 1130511267736879112) (lf 1663051) (lf 1663051)) (node (lf 9224480056519836713138) (lf 114359276273686) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 96216999387275) (lf 1008900885470511148) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864371) (lf 8265006121918684200988) (lf 64325255864371) (lf 64325255864371)) (node (lf 14967038103) (lf 1130504671606538262) (lf 14967038103) (lf 14967038103)) (node (lf 9445881521099734106334) (lf 134156257230956) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6641530511650192507012) (lf 15033720928) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526425) (lf 7822203208151649861676) (lf 12953526425) (lf 12953526425)) (node (lf 17114587351) (lf 1130537659237564472) (lf 17114587351) (lf 17114587351)) (lf 3178809)) (node (node (lf 990895282651873420) (lf 7379508356586416799760) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581121) (lf 100067638165556) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 101164197019656) (lf 7449927751) (lf 7449927751)) (lf 3162487)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 8265096187314162008080) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 109963377180726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742763) (lf 1153030365385375752) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731907717) (lf 10469531676) (lf 9731907717) (lf 9731907717)) (node (lf 130304812884133) (lf 9371909843336049639448) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071978771065127054) (lf 1130511268005314572) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13798700558169410289718) (lf 101166076067876) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 44531361898505) (lf 878301994975412276) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772796967) (lf 8264916051025648255006) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843401) (lf 16845946950) (lf 1843401) (lf 1843401)) (node (lf 3514795) (lf 1153030368606601272) (lf 3514795) (lf 3514795))) (node (node (lf 100615985504407) (lf 6346364587667236257808) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466523) (lf 9371810775139363586092) (lf 1466523) (lf 1466523)) (node (lf 942183) (lf 1130517868967493702) (lf 942183) (lf 942183)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 9664225296) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 7084261376612771282968) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 7896161332227578953792) (lf 1646665) (lf 1646665)) (node (lf 15906668716) (lf 8781325797102559870990) (lf 15906668716) (lf 15906668716))) (node (node (lf 1155085) (lf 864777994370547742) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 7379472334386467536924) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 1130504671069667342) (lf 16309215443) (lf 16309215443)) (node (lf 2023669) (lf 107764488110136) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 864791194952532022) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 7379517371482252951582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 1062939682415673380) (lf 2056415) (lf 2056415)) (node (lf 3375389) (lf 1153051260267364422) (lf 3375389) (lf 3375389))) (node (node (lf 7896026205551422750854) (lf 6420178585559972954128) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499741) (lf 7896017207143898185774) (lf 499741) (lf 499741)) (node (lf 1990819) (lf 1130533262801600592) (lf 1990819) (lf 1990819)) (lf 3424599))) (node (node (node (lf 13221798021) (lf 810731500307120152) (lf 13221798021) (lf 13221798021)) (node (lf 12416508041) (lf 6715398552731947221016) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614601) (lf 9371954912317672259668) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944145) (lf 129752305074196) (lf 7449944145) (lf 7449944145))) (node (node (lf 774698310208405636) (lf 878297596391964716) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 532497) (lf 7379508363183486566428) (lf 532497) (lf 532497)) (node (lf 121510330671253) (lf 738675560972320788) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089211) (lf 129755660517446) (lf 2089211) (lf 2089211))) (node (node (lf 86321931657363) (lf 13087801408) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526455) (lf 139648580960286) (lf 12953526455) (lf 12953526455)) (node (lf 123160135106716) (lf 1130534359494672422) (lf 123160135106716) (lf 123160135106716)) (lf 3211559)) (node (node (lf 1286299) (lf 8264916043329066860560) (lf 1286299) (lf 1286299)) (node (lf 8523341871) (lf 9371846805035894243374) (lf 8523341871) (lf 8523341871)) (node (lf 16443613413) (lf 1130537662727225452) (lf 16443613413) (lf 16443613413)) (lf 3260771))) (node (node (node (lf 10134610055) (lf 1008895936929988632) (lf 10134610055) (lf 10134610055)) (node (lf 11745468587) (lf 7822239225953552613400) (lf 11745468587) (lf 11745468587)) (node (lf 14027415751) (lf 1130517864806744072) (lf 14027415751) (lf 14027415751)) (node (lf 7852564565) (lf 17181098006) (lf 7852564565) (lf 7852564565))) (node (node (lf 9731956871) (lf 819750800632234030) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864341) (lf 116558702215196) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 1130512368188047382) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249067233) (lf 17181868148) (lf 17249067233) (lf 17249067233))) (node (node (lf 7822230220957683957892) (lf 17046683715) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499763) (lf 7084360466799689891884) (lf 499763) (lf 499763)) (node (lf 17114587295) (lf 891820488761327684) (lf 17114587295) (lf 17114587295)) (lf 3359035)) (node (node (lf 10551960965571011592206) (lf 9371756716550672252944) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1153027620231151800) (lf 9371810779537410097204) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 127552476479496) (lf 6912794663) (lf 6912794663)) (lf 3309943)))) (node (node (node (node (lf 1335431) (lf 684626312694005776) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 6420169582758764707864) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 954873085387358340) (lf 123157516910646) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040943819) (lf 78074720927756) (lf 16040943819) (lf 16040943819))) (node (node (lf 110511187435657) (lf 1144021518205829148) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062944631225090188) (lf 6641539521041959993372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750363153) (lf 1044920335097200652) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880247) (lf 127554355527716) (lf 16577880247) (lf 16577880247))) (node (node (lf 5435957257) (lf 12080930868) (lf 5435957257) (lf 5435957257)) (node (lf 65424767508503) (lf 7822203200455068467230) (lf 65424767508503) (lf 65424767508503)) (node (lf 778333) (lf 16846225512) (lf 778333) (lf 778333)) (node (lf 3293449) (lf 8707908139066776682552) (lf 3293449) (lf 3293449))) (node (node (lf 100615985488019) (lf 7084234350616960499728) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056347) (lf 116559775957036) (lf 2056347) (lf 2056347)) (node (lf 1925349) (lf 1130533262130511942) (lf 1925349) (lf 1925349)) (lf 3457353))) (node (node (node (lf 2483200005) (lf 1008885487811190800) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 9371657641756916432920) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 9371909865326282195008) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523735087) (lf 114358739402766) (lf 8523735087) (lf 8523735087))) (node (node (lf 24740957888517) (lf 13087522846) (lf 24740957888517) (lf 24740957888517)) (node (lf 1071961176664260750) (lf 8264916049926136627228) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 1130512367651176462) (lf 1744981) (lf 1744981)) (node (lf 2023657) (lf 129754720993336) (lf 2023657) (lf 2023657))) (node (node (lf 7748434236364146507923) (lf 954863187500105782) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 8264961087021922041886) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 1130504672680280102) (lf 2056395) (lf 2056395)) (node (lf 3522845) (lf 9076843033735778336848) (lf 3522845) (lf 3522845))) (node (node (lf 31337759301641) (lf 7379409277394614468624) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058221) (lf 7379517380278345973806) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 1130538760359821392) (lf 7047258181) (lf 7047258181)) (lf 3440987))) (node (node (node (lf 2617319431) (lf 878301993096364056) (lf 2617319431) (lf 2617319431)) (node (lf 15637880997) (lf 7822203197156533583896) (lf 15637880997) (lf 15637880997)) (node (lf 14027399365) (lf 1130481580922486792) (lf 14027399365) (lf 14027399365)) (node (lf 893009) (lf 7674593213570546450452) (lf 893009) (lf 893009))) (node (node (lf 1171471) (lf 819749701120606252) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 7084369465202851627036) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 891797948303196180) (lf 65426780905495) (lf 65426780905495)) (node (lf 208914994659388) (lf 127557308317776) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 86321931657349) (lf 13422362691) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515703) (lf 8265105202209998159902) (lf 1515703) (lf 1515703)) (node (lf 6510338079) (lf 1130511270958104632) (lf 6510338079) (lf 6510338079)) (lf 3326247)) (node (node (lf 1286173) (lf 7084333429808762830864) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 139649654702126) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 140754334695542) (lf 16443547813) (lf 16443547813)) (lf 3309929))) (node (node (node (lf 13355901063) (lf 1143997876692082712) (lf 13355901063) (lf 13355901063)) (node (lf 15772016811) (lf 7896071238244798824472) (lf 15772016811) (lf 15772016811)) (node (lf 16040730823) (lf 1071941932593037320) (lf 16040730823) (lf 16040730823)) (node (lf 16443662549) (lf 7674728322658879438870) (lf 16443662549) (lf 16443662549))) (node (node (lf 96217938911371) (lf 900827139535339566) (lf 96217938911371) (lf 96217938911371)) (node (lf 99517816152213) (lf 7896161312436369653788) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101255893) (lf 1071941933532561430) (lf 15101255893) (lf 15101255893)) (node (lf 141304291655872) (lf 7674728331454972461094) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 30238650343447) (lf 1008922871206674499) (lf 30238650343447) (lf 30238650343447)) (node (lf 417835) (lf 8264952087519248678956) (lf 417835) (lf 417835)) (node (lf 193520556818524) (lf 1130517868833275972) (lf 193520556818524) (lf 193520556818524)) (lf 3350935)) (node (node (lf 855771350710796430) (lf 8264961079325340647440) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140750441906360) (lf 117659824472116) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040911047) (lf 7674593206973476683784) (lf 16040911047) (lf 16040911047)) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 3473789) (lf 155655) (lf 155655)) (node (lf 303139) (lf 8265006115321614434320) (lf 303139) (lf 303139)) (node (lf 680003) (lf 8265105214304626065460) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 1153022668803866632) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9740205138888510980100) (lf 878296495806578716) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315234853) (lf 9371846792941266337816) (lf 7315234853) (lf 7315234853)) (node (lf 16040681615) (lf 698136016963354636) (lf 16040681615) (lf 16040681615)) (node (lf 2023543) (lf 8707800033984021921814) (lf 2023543) (lf 2023543))) (node (node (lf 11745222791) (lf 963865988708352046) (lf 11745222791) (lf 11745222791)) (node (lf 6936804533563976614036) (lf 6420241643651337650206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761481) (lf 16845684774) (lf 1761481) (lf 1761481)) (node (lf 3227907) (lf 1153035864956862502) (lf 3227907) (lf 3227907))) (node (node (lf 47832447049751) (lf 1008923977362178134) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548443) (lf 7896026213243641315372) (lf 1548443) (lf 1548443)) (node (lf 17248821471) (lf 1071964473856475204) (lf 17248821471) (lf 17248821471)) (lf 3522881))) (node (node (node (lf 1335443) (lf 810737552788455440) (lf 1335443) (lf 1335443)) (node (lf 15369412773) (lf 85772107743256) (lf 15369412773) (lf 15369412773)) (node (lf 12027736550504451858498) (lf 9371954895824997842998) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 893029) (lf 108861046964236) (lf 893029) (lf 893029))) (node (node (lf 2885787659) (lf 810737553727979550) (lf 2885787659) (lf 2885787659)) (node (lf 3154468903) (lf 7895918118056491204636) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 140747891376140) (lf 15101206673) (lf 15101206673)) (node (lf 16577650871) (lf 108862791794726) (lf 16577650871) (lf 16577650871))) (node (node (lf 114908697043081) (lf 1008905279020367907) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407855638) (lf 7084360459103108497438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 2097403) (lf 1827037) (lf 1827037)) (node (lf 3162383) (lf 8707800059272789360708) (lf 3162383) (lf 3162383))) (node (node (lf 118209782210711) (lf 6346382602065745772560) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575901) (lf 9371900847131911159852) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 1107994367903711259) (lf 1990887) (lf 1990887)) (lf 3277139))) (node (node (node (lf 11074084997) (lf 878287699444989976) (lf 11074084997) (lf 11074084997)) (node (lf 15503515783) (lf 7379472332187444281368) (lf 15503515783) (lf 15503515783)) (node (lf 57729259970569) (lf 117661971955796) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773452463) (lf 82473304375316) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293049483) (lf 1008895937332641822) (lf 95118293049483) (lf 95118293049483)) (node (lf 385069) (lf 7379481341585722294300) (lf 385069) (lf 385069)) (node (lf 12544308438262509879316) (lf 1062934733740933134) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007273) (lf 114362363281476) (lf 2007273) (lf 2007273))) (node (node (lf 29139004497941) (lf 1144014371850010678) (lf 29139004497941) (lf 29139004497941)) (node (lf 1405154423445291032) (lf 9371810767442782191646) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 794717) (lf 936839992360697894) (lf 794717) (lf 794717)) (node (lf 3522847) (lf 1153056758496673872) (lf 3522847) (lf 3522847))) (node (node (lf 10268893321) (lf 6420241635954756255760) (lf 10268893321) (lf 10268893321)) (node (lf 4362592303) (lf 9371765740242601426990) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 1099005862830047336) (lf 7852564549) (lf 7852564549)) (lf 3440993))) (node (node (node (lf 2617434119) (lf 10939990040) (lf 2617434119) (lf 2617434119)) (node (lf 127554490237064) (lf 7084360455804573614104) (lf 127554490237064) (lf 127554490237064)) (node (lf 14027399305) (lf 738675560167014408) (lf 14027399305) (lf 14027399305)) (node (lf 16443662547) (lf 101165136543766) (lf 16443662547) (lf 16443662547))) (node (node (lf 81604190059559036492267526) (lf 11543273516) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16308920467) (lf 105563585773596) (lf 16308920467) (lf 16308920467)) (node (lf 16577650899) (lf 1098963531162615828) (lf 16577650899) (lf 16577650899)) (node (lf 1720444884026638398) (lf 129757942218856) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 99516339626117) (lf 14228676692) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416622745) (lf 7084333445201925619756) (lf 12416622745) (lf 12416622745)) (node (lf 17114603743) (lf 1130533261190987832) (lf 17114603743) (lf 17114603743)) (lf 3424565)) (node (node (lf 846763051944411276) (lf 9371729694952907980816) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819226783) (lf 9371909855430677545006) (lf 12819226783) (lf 12819226783)) (node (lf 7047274567) (lf 7231799291609604079624) (lf 7047274567) (lf 7047274567)) (lf 3195253)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 117657408552976) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 7896071254737473241142) (lf 1728707) (lf 1728707)) (node (lf 1908965) (lf 1153029265873731592) (lf 1908965) (lf 1908965))) (node (node (lf 9731907719) (lf 864780749122306076) (lf 9731907719) (lf 9731907719)) (node (lf 95119232770189) (lf 139648178307096) (lf 95119232770189) (lf 95119232770189)) (node (lf 999913480043151502) (lf 747682759690207244) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 69826975031351) (lf 1153049058022850582) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9346855575561) (lf 1144009973803499566) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857884217955877012) (lf 94568603549726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101239449) (lf 16845930564) (lf 15101239449) (lf 15101239449)) (node (lf 3326211) (lf 1153029269094957112) (lf 3326211) (lf 3326211))) (node (node (lf 87421443301523) (lf 1144037459110920259) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564827) (lf 7822284272944942678060) (lf 1564827) (lf 1564827)) (node (lf 141302345474257) (lf 1107993268392067099) (lf 141302345474257) (lf 141302345474257)) (lf 3260741))) (node (node (node (lf 872488965) (lf 878307490117713936) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 6346391613663047041048) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430052551) (lf 117660629778496) (lf 14430052551) (lf 14430052551)) (node (lf 130307833233580) (lf 135249326424076) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11476787339) (lf 819741998096760862) (lf 11476787339) (lf 11476787339)) (node (lf 7449468943) (lf 6641602571436743295004) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 738675560569667598) (lf 14430150867) (lf 14430150867)) (node (lf 9372058511608756486326) (lf 130853024677926) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 114358941237388) (lf 1144013272338382900) (lf 114358941237388) (lf 114358941237388)) (node (lf 7010591510958326464662) (lf 8264952079822667284510) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 891802896575283236) (lf 1810587) (lf 1810587)) (node (lf 3162391) (lf 8707800060372300988486) (lf 3162391) (lf 3162391))) (node (node (lf 7896026205551489900690) (lf 85771570872336) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499765) (lf 6715425586424339398702) (lf 499765) (lf 499765)) (node (lf 1925315) (lf 1044949473161969744) (lf 1925315) (lf 1925315)) (lf 3539285))) (node (node (node (lf 13221601413) (lf 878296495538143256) (lf 13221601413) (lf 13221601413)) (node (lf 12416508069) (lf 8264916047727113371672) (lf 12416508069) (lf 12416508069)) (node (lf 13490512069) (lf 139652339056726) (lf 13490512069) (lf 13490512069)) (node (lf 7449976937) (lf 108861583835156) (lf 7449976937) (lf 7449976937))) (node (node (lf 95118293049477) (lf 1144021518340046878) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362444817) (lf 8264925057125391384604) (lf 4362444817) (lf 4362444817)) (node (lf 16443416773) (lf 1130538755930636302) (lf 16443416773) (lf 16443416773)) (node (lf 2105529) (lf 17181474884) (lf 2105529) (lf 2105529))) (node (node (lf 46731190509573) (lf 12885426211) (lf 46731190509573) (lf 46731190509573)) (node (lf 12416639157) (lf 116558836432926) (lf 12416639157) (lf 12416639157)) (node (lf 761885) (lf 1062940781927301158) (lf 761885) (lf 761885)) (node (lf 3260709) (lf 1153052362329145452) (lf 3260709) (lf 3260709))) (node (node (lf 828746454143238280) (lf 7379472327789397770256) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309023) (lf 8265006131814288850990) (lf 4228309023) (lf 4228309023)) (node (lf 16443580645) (lf 1071986464089030764) (lf 16443580645) (lf 16443580645)) (lf 3539297))) (node (node (node (lf 10134560903) (lf 954846689523949592) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 8264952076524132401176) (lf 1400875) (lf 1400875)) (node (lf 1486246156182241290) (lf 891797947497889800) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 2007157) (lf 127553416003606) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 1144008874291871788) (lf 9731956875) (lf 9731956875)) (node (lf 64324987412501) (lf 9371810766343270563868) (lf 64324987412501) (lf 64324987412501)) (node (lf 16577650887) (lf 882790749182656534) (lf 16577650887) (lf 16577650887)) (node (lf 9445881521099733975230) (lf 135255768875116) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7822122132367603810436) (lf 15033172035) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1581241) (lf 7895990184446622285868) (lf 1581241) (lf 1581241)) (node (lf 14967038111) (lf 1130538758749208632) (lf 14967038111) (lf 14967038111)) (lf 3277113)) (node (node (lf 8117414155484147122316) (lf 98965710602256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047702584) (lf 8264961099116549947444) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927719) (lf 107761266884616) (lf 7449927719) (lf 7449927719)) (lf 3211639)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 9371900831738748370960) (lf 1351717) (lf 1351717)) (node (lf 11953940565910645915652) (lf 7896107283534492270646) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 8560226073697495678984) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268778629) (lf 13087506460) (lf 10268778629) (lf 10268778629)) (node (lf 130303739076749) (lf 9371954879332323426328) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978770662473870) (lf 891797947766325260) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13798732086115580952630) (lf 107763145932836) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 5435957263) (lf 864790095440904244) (lf 5435957263) (lf 5435957263)) (node (lf 31339772796951) (lf 9371720695450234617886) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843353) (lf 13959913552) (lf 1843353) (lf 1843353)) (node (lf 3547567) (lf 8560226100085774745656) (lf 3547567) (lf 3547567))) (node (node (lf 118208171548823) (lf 6420151563962208682000) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056371) (lf 109962706092076) (lf 2056371) (lf 2056371)) (node (lf 843843) (lf 1044943975603830854) (lf 843843) (lf 843843)) (lf 3227975))) (node (node (node (lf 1409392645) (lf 13087408144) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109418018) (lf 86871619387416) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120453701) (lf 8265096213702441074752) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 91268994875406) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559947) (lf 878307491057238046) (lf 15944059559947) (lf 15944059559947)) (node (lf 855780147877691534) (lf 94568469331996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134419) (lf 882790748645785614) (lf 14430134419) (lf 14430134419)) (node (lf 17249001705) (lf 108863999754296) (lf 17249001705) (lf 17249001705))) (node (node (lf 10134659219) (lf 864791188510081078) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 100066161770526) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 1130533259848810532) (lf 1826971) (lf 1826971)) (node (lf 3391773) (lf 8707908152260916215888) (lf 3391773) (lf 3391773))) (node (node (lf 1253401) (lf 6641539514444890226704) (lf 1253401) (lf 1253401)) (node (lf 12953559221) (lf 8264952088618760306734) (lf 12953559221) (lf 12953559221)) (node (lf 8929278100447367282850) (lf 1071971070926241872) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490135))) (node (node (node (lf 1105927) (lf 878300893584719896) (lf 1105927) (lf 1105927)) (node (lf 15637880999) (lf 7084333434206809341976) (lf 15637880999) (lf 15637880999)) (node (lf 15638012103) (lf 9371954913417183887446) (lf 15638012103) (lf 15638012103)) (node (lf 909417) (lf 134150351650836) (lf 909417) (lf 909417))) (node (node (lf 774704907479523466) (lf 810742494416699427) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1466419) (lf 98966515908636) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1130494775867523092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056435) (lf 134153707094086) (lf 2056435) (lf 2056435))) (node (node (lf 99516071190675) (lf 963875879145463872) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288719513) (lf 7896161313535881281566) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826911) (lf 1130537658029604902) (lf 1826911) (lf 1826911)) (lf 3227943)) (node (node (lf 1302683) (lf 9371720687753653223440) (lf 1302683) (lf 1302683)) (node (lf 8523341855) (lf 116559910174766) (lf 8523341855) (lf 8523341855)) (node (lf 15906676933) (lf 140754334613612) (lf 15906676933) (lf 15906676933)) (lf 3309923))) (node (node (node (lf 11208351879) (lf 1008889885857701912) (lf 11208351879) (lf 11208351879)) (node (lf 11611234443) (lf 8264961083723387158552) (lf 11611234443) (lf 11611234443)) (node (lf 16040730827) (lf 1130531058946473992) (lf 16040730827) (lf 16040730827)) (node (lf 7852564533) (lf 7674593214670058078230) (lf 7852564533) (lf 7852564533))) (node (node (lf 96217938927759) (lf 878301994572759086) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987297813) (lf 117658213859356) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164759) (lf 936833944711200790) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249067201) (lf 17181884534) (lf 17249067201) (lf 17249067201))) (node (node (lf 7822230220957885309060) (lf 17047249022) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 499739) (lf 7379508371979579588652) (lf 499739) (lf 499739)) (node (lf 1843297) (lf 1130512371275055172) (lf 1843297) (lf 1843297)) (lf 3391803)) (node (node (lf 10551960982613777399830) (lf 7084369458605781860368) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1153027620231151800) (lf 109963242962996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 129751499767816) (lf 16040927463) (lf 16040927463)) (lf 3342711)))) (node (node (node (node (lf 1597575) (lf 878285499884830736) (lf 1597575) (lf 1597575)) (node (lf 12148121765) (lf 6641530511643681980440) (lf 12148121765) (lf 12148121765)) (node (lf 1026930679425286276) (lf 139650191573046) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943787) (lf 81373255860236) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490069641) (lf 774706000279396382) (lf 13490069641) (lf 13490069641)) (node (lf 1062952877763674252) (lf 6715326497336932417564) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436416017) (lf 1062934733606715404) (lf 5436416017) (lf 5436416017)) (node (lf 17114783975) (lf 129753378816036) (lf 17114783975) (lf 17114783975))) (node (node (lf 10035389073414974177288) (lf 12080144436) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65424633258007) (lf 7895990176750040891422) (lf 65424633258007) (lf 65424633258007)) (node (lf 761939) (lf 15838961772) (lf 761939) (lf 761939)) (node (lf 3326217) (lf 7674737355146901635140) (lf 3326217) (lf 3326217))) (node (node (lf 118208171532435) (lf 83572547584016) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 117659287601196) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990885) (lf 1071965573368102982) (lf 1990885) (lf 1990885)) (lf 3244363))) (node (node (node (lf 4630683653) (lf 1008913528579162128) (lf 4630683653) (lf 4630683653)) (node (lf 12282355879) (lf 6420241640352802766872) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453641) (lf 9371954901322555981888) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114718443) (lf 127552879132686) (lf 17114718443) (lf 17114718443))) (node (node (lf 80999653353768227677749252) (lf 954852741804097566) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071961176664227982) (lf 9371720694350722990108) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 936833944174329870) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023609) (lf 130854232637496) (lf 2023609) (lf 2023609))) (node (node (lf 1220629) (lf 954863182198366262) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 9371765731446508404766) (lf 31339772813337) (lf 31339772813337)) (node (lf 1663131) (lf 882796796832153638) (lf 1663131) (lf 1663131)) (node (lf 3359007) (lf 1153049061915164752) (lf 3359007) (lf 3359007))) (node (node (lf 31337759285257) (lf 86871082516496) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058205) (lf 100067235512366) (lf 12685058205) (lf 12685058205)) (node (lf 7047258149) (lf 1062977065811017832) (lf 7047258149) (lf 7047258149)) (lf 3490139))) (node (node (node (lf 4764803079) (lf 864780748853870616) (lf 4764803079) (lf 4764803079)) (node (lf 15637717129) (lf 7895990173451506008088) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035269) (lf 1130484879457419272) (lf 128107132035269) (lf 128107132035269)) (node (lf 860241) (lf 8707800032884510294036) (lf 860241) (lf 860241))) (node (node (lf 17043571204107) (lf 864785697394393132) (lf 17043571204107) (lf 17043571204107)) (node (lf 12148170899) (lf 100066027552796) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 936833944576983060) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 208914457788476) (lf 130855843250256) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 99516339658901) (lf 13423370312) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639129) (lf 9371909846634584522782) (lf 12416639129) (lf 12416639129)) (node (lf 8523604055) (lf 891813891691561016) (lf 8523604055) (lf 8523604055)) (lf 3162411)) (node (node (lf 10478164980977407000588) (lf 7379481334988652527632) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114341567) (lf 7896161322331974303790) (lf 17114341567) (lf 17114341567)) (node (lf 15369543845) (lf 76974940848136) (lf 15369543845) (lf 15369543845)) (lf 3342697))) (node (node (node (lf 13356032135) (lf 1144021517937393688) (lf 13356032135) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 8265006119719660945432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027382927) (lf 1130534357481406472) (lf 14027382927) (lf 14027382927)) (node (lf 16443662517) (lf 8560172038198548529174) (lf 16443662517) (lf 16443662517))) (node (node (lf 10671480971) (lf 11677319203) (lf 10671480971) (lf 10671480971)) (node (lf 101716973625493) (lf 9371900838335818137628) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150857) (lf 1130534358420930582) (lf 14430150857) (lf 14430150857)) (node (lf 3162371) (lf 7674737338654227218470) (lf 3162371) (lf 3162371))) (node (node (lf 47830836387863) (lf 1008922877850550356) (lf 47830836387863) (lf 47830836387863)) (node (lf 11584834534455200006170) (lf 9371756731943835041836) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1585320401457348688) (lf 1044942876092203076) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375425)) (node (node (lf 999886538786652302) (lf 9371765723749927010320) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1597507) (lf 123157382692916) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 7231952413996934955016) (lf 16040911015) (lf 16040911015)) (lf 3375485))))) (node (node (node (node (node (lf 548871) (lf 3506557) (lf 548871) (lf 548871)) (node (lf 319523) (lf 9371810759746200797200) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 9371954894725486215220) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 7305793433487435923464) (lf 1908841) (lf 1908841))) (node (node (lf 9740205143286557491204) (lf 878297595318222876) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7315234829) (lf 116558433779736) (lf 7315234829) (lf 7315234829)) (node (lf 14966907023) (lf 698139315498287116) (lf 14966907023) (lf 14966907023)) (node (lf 69826975260759) (lf 8781587010278994346006) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 11745353871) (lf 963865983540813870) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424759972) (lf 6641602572536254922782) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761433) (lf 12349300792) (lf 1761433) (lf 1761433)) (node (lf 3260675) (lf 7305793459875714990136) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279848181778) (lf 1144031964036055126) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 2056381) (lf 8264961094718503436332) (lf 2056381) (lf 2056381)) (node (lf 141302345490641) (lf 1130534361507938372) (lf 141302345490641) (lf 141302345490641)) (lf 3547567))) (node (node (node (lf 1597587) (lf 819744752043212816) (lf 1597587) (lf 1597587)) (node (lf 15369281669) (lf 7895909108658213191704) (lf 15369281669) (lf 15369281669)) (node (lf 12027736542807803314182) (lf 109964048269376) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 892973) (lf 114358605185036) (lf 892973) (lf 892973))) (node (node (lf 5033287691) (lf 810734798842003486) (lf 5033287691) (lf 5033287691)) (node (lf 3154468879) (lf 8264852999531353325596) (lf 3154468879) (lf 3154468879)) (node (lf 123159329702032) (lf 698140415144149006) (lf 123159329702032) (lf 123159329702032)) (node (lf 140204310421687) (lf 114360350015526) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 79724123619464) (lf 1008905283517022260) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730988573316399126) (lf 7379508364282998194206) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810643) (lf 747687708499165220) (lf 1810643) (lf 1810643)) (node (lf 3244303) (lf 1153035866970128452) (lf 3244303) (lf 3244303))) (node (node (lf 118209782145159) (lf 6420169578360718196752) (lf 118209782145159) (lf 118209782145159)) (node (lf 532541) (lf 8265105209906579554348) (lf 532541) (lf 532541)) (node (lf 1892547) (lf 1130538759688732742) (lf 1892547) (lf 1892547)) (lf 3375445))) (node (node (node (lf 13221568645) (lf 711652308504789016) (lf 13221568645) (lf 13221568645)) (node (lf 100617059360903) (lf 94568200896536) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 123159530176596) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911023) (lf 90169885884436) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720901) (lf 1008893184392585246) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362461201) (lf 95667980976156) (lf 4362461201) (lf 4362461201)) (node (lf 14295916693) (lf 1071941932995690510) (lf 14295916693) (lf 14295916693)) (node (lf 2007225) (lf 127556503011396) (lf 2007225) (lf 2007225))) (node (node (lf 46731190542357) (lf 1144014369366499382) (lf 46731190542357) (lf 46731190542357)) (node (lf 1405158271937331224) (lf 109961766567966) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6510321693) (lf 1130517866820010022) (lf 6510321693) (lf 6510321693)) (node (lf 3178789) (lf 8781713156148537688168) (lf 3178789) (lf 3178789))) (node (node (lf 10268876937) (lf 6641602564839673528336) (lf 10268876937) (lf 10268876937)) (node (lf 4362592287) (lf 105564793733166) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 1108013062084804712) (lf 7852564517) (lf 7852564517)) (lf 3473761))) (node (node (node (lf 4764917767) (lf 10201096216) (lf 4764917767) (lf 4764917767)) (node (lf 1044936279761125512) (lf 7379508360984463310872) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128107132035209) (lf 1130504670667014152) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577880275) (lf 107762206408726) (lf 16577880275) (lf 16577880275))) (node (node (lf 9961448974183116652550) (lf 13087637548) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8929043885775664726162) (lf 7822284264148849655836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134423) (lf 10403102742) (lf 14430134423) (lf 14430134423)) (node (lf 14093884494345342271550) (lf 135255500439656) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 117108525670533) (lf 14362001475) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515701) (lf 7379481350381815316524) (lf 1515701) (lf 1515701)) (node (lf 15101321375) (lf 1130534360702631992) (lf 15101321375) (lf 15101321375)) (lf 3359031)) (node (node (lf 990878240020267148) (lf 6715425569931664982032) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325167) (lf 9371954891426951331886) (lf 17114325167) (lf 17114325167)) (node (lf 7047274535) (lf 7674521149379438624776) (lf 7047274535) (lf 7047274535)) (lf 3277173)))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 123154966773776) (lf 1368227) (lf 1368227)) (node (lf 55531042054213) (lf 8265006136212335362102) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908937) (lf 7674737322161552801800) (lf 1908937) (lf 1908937))) (node (node (lf 10268778631) (lf 900827138327379996) (lf 10268778631) (lf 10268778631)) (node (lf 130303739125925) (lf 8265096191712208519192) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071971074081079438) (lf 1130504670935449612) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 13798732086116386390102) (lf 1153051257046138902) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1140973581) (lf 1144021519413788718) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424645268) (lf 7822194193255813709854) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1745097) (lf 13288128539) (lf 1745097) (lf 1745097)) (node (lf 3416479) (lf 7674737348549831868472) (lf 3416479) (lf 3416479))) (node (node (lf 100615582834835) (lf 5756068777307456864272) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056383) (lf 7896071249239915102252) (lf 2056383) (lf 2056383)) (node (lf 17248821457) (lf 140754334285892) (lf 17248821457) (lf 17248821457)) (lf 3293509))) (node (node (node (lf 1409359877) (lf 900827137522073616) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 6420178589958019465240) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430036103) (lf 123158187999296) (lf 14430036103) (lf 14430036103)) (node (lf 15906717868) (lf 17181016076) (lf 15906717868) (lf 15906717868))) (node (node (lf 13624270987) (lf 878301993499017246) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 6715389547731715719196) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309199059) (lf 747682759824424974) (lf 16309199059) (lf 16309199059)) (node (lf 17249001717) (lf 135251071254566) (lf 17249001717) (lf 17249001717))) (node (node (lf 114358941237384) (lf 1144013269854871604) (lf 114358941237384) (lf 114358941237384)) (node (lf 9076653869361651925158) (lf 9371756724247253647390) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 1130512369127571492) (lf 1827027) (lf 1827027)) (node (lf 3326231) (lf 9076734941847163109446) (lf 3326231) (lf 3326231))) (node (node (lf 7896026202252887867526) (lf 7822122127965194256400) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094009373) (lf 7084360467899201519662) (lf 4094009373) (lf 4094009373)) (node (lf 1925283) (lf 1130531063778312272) (lf 1925283) (lf 1925283)) (lf 3359063))) (node (node (node (lf 11074183301) (lf 878297595049787416) (lf 11074183301) (lf 11074183301)) (node (lf 11208532105) (lf 9371720692151699734552) (lf 11208532105) (lf 11208532105)) (node (lf 110514274869385) (lf 139653010145376) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976913) (lf 114359142055956) (lf 7449976913) (lf 7449976913))) (node (node (lf 6346382602072256233604) (lf 783720896249823267) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 532525) (lf 9371729701549977747484) (lf 532525) (lf 532525)) (node (lf 14295802005) (lf 9932333076) (lf 14295802005) (lf 14295802005)) (node (lf 1908921) (lf 114362497499206) (lf 1908921) (lf 1908921))) (node (node (lf 46732801187861) (lf 12886237248) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107974297) (lf 117658348077086) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101304989) (lf 1130533259983028262) (lf 15101304989) (lf 15101304989)) (lf 3309861)) (node (node (lf 237595) (lf 94567664025616) (lf 237595) (lf 237595)) (node (lf 8523341879) (lf 109962840309806) (lf 8523341879) (lf 8523341879)) (node (lf 15638241477) (lf 1130534364192292972) (lf 15638241477) (lf 15638241477)) (lf 3195235))) (node (node (node (lf 11208302727) (lf 963853888912908312) (lf 11208302727) (lf 11208302727)) (node (lf 3154485291) (lf 7084369463003828371480) (lf 3154485291) (lf 3154485291)) (node (lf 1925323) (lf 1130512367248523272) (lf 1925323) (lf 1925323)) (node (lf 7852679253) (lf 134150485868566) (lf 7852679253) (lf 7852679253))) (node (node (lf 87420906365063) (lf 810743601377476654) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638464533) (lf 109961632350236) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430036119) (lf 1130511268676403222) (lf 14430036119) (lf 14430036119)) (node (lf 9445881521099197104318) (lf 17181802604) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7822230220957885309074) (lf 15033983072) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526425) (lf 8264925065921484406828) (lf 12953526425) (lf 12953526425)) (node (lf 2089183) (lf 140749837656120) (lf 2089183) (lf 2089183)) (lf 3309881)) (node (node (lf 1302559) (lf 7822230214356251344912) (lf 1302559) (lf 1302559)) (node (lf 141300197728441) (lf 105565196386356) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986798663) (lf 108860778528776) (lf 7986798663) (lf 7986798663)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 107214463729699) (lf 1138823) (lf 1138823)) (node (lf 10773348923200854310916) (lf 9371954874934276915216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182341) (lf 116560447045686) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906726091) (lf 1153035862943596552) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490004101) (lf 954852741669879836) (lf 13490004101) (lf 13490004101)) (node (lf 846771849111306380) (lf 6346391615862070296604) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712209) (lf 936833944040112140) (lf 1712209) (lf 1712209)) (node (lf 17114783987) (lf 108862657576996) (lf 17114783987) (lf 17114783987))) (node (node (lf 1140957193) (lf 864790088998453300) (lf 1140957193) (lf 1140957193)) (node (lf 31339772698647) (lf 6641611579735509680158) (lf 31339772698647) (lf 31339772698647)) (node (lf 1646745) (lf 16846028880) (lf 1646745) (lf 1646745)) (node (lf 3178761) (lf 8707800052675719594040) (lf 3178761) (lf 3178761))) (node (node (lf 100615582834823) (lf 6641512492847125954576) (lf 100615582834823) (lf 100615582834823)) (node (lf 1400987) (lf 7896107278036934131756) (lf 1400987) (lf 1400987)) (node (lf 106994141370981130044981282) (lf 1130531063107223622) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293511))) (node (node (node (lf 2483134469) (lf 963877532305375248) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 7895918115857467949080) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 9371900858127027437632) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523735147) (lf 107761669537806) (lf 8523735147) (lf 8523735147))) (node (node (lf 15944059559941) (lf 900827138461597726) (lf 15944059559941) (lf 15944059559941)) (node (lf 1071961176664260774) (lf 7822194192156302082076) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309182611) (lf 1130511268139532302) (lf 16309182611) (lf 16309182611)) (node (lf 2105591) (lf 114361557975096) (lf 2105591) (lf 2105591))) (node (node (lf 14161191059) (lf 878307492667850806) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 7822239229252087496734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 1071946881670430756) (lf 1728715) (lf 1728715)) (node (lf 3440925) (lf 8781695128555888640080) (lf 3440925) (lf 3440925))) (node (node (lf 13745439023113) (lf 6715326490739862650896) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 9371756733043346669614) (lf 12953559213) (lf 12953559213)) (node (lf 7315726437) (lf 1130534362313244752) (lf 7315726437) (lf 7315726437)) (lf 3359067))) (node (node (node (lf 1006706695) (lf 819744752580083736) (lf 1006706695) (lf 1006706695)) (node (lf 15637733513) (lf 7379481339386699038744) (lf 15637733513) (lf 15637733513)) (node (lf 13490512009) (lf 698134917183275016) (lf 13490512009) (lf 13490512009)) (node (lf 909393) (lf 135249863294996) (lf 909393) (lf 909393))) (node (node (lf 774704907278172292) (lf 810742501865848876) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3691421747) (lf 8264952078723155656732) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 882790749048438804) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 135253218738246) (lf 2056427) (lf 2056427))) (node (node (lf 99516339626131) (lf 1008911876090257472) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526455) (lf 8265096195010743402526) (lf 12953526455) (lf 12953526455)) (node (lf 6510338135) (lf 1130538757541249062) (lf 6510338135) (lf 6510338135)) (lf 3260711)) (node (node (lf 1269907) (lf 6641611572038928285712) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 117659421818926) (lf 12953575607) (lf 12953575607)) (node (lf 15906676901) (lf 1130538762373087342) (lf 15906676901) (lf 15906676901)) (lf 3178857))) (node (node (node (lf 13355835527) (lf 1008913529116033048) (lf 13355835527) (lf 13355835527)) (node (lf 15772000427) (lf 9371765728147973521432) (lf 15772000427) (lf 15772000427)) (node (lf 14027415695) (lf 1062934733338279944) (lf 14027415695) (lf 14027415695)) (node (lf 7852433461) (lf 8781397859094644441110) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671497359) (lf 864786796906020910) (lf 10671497359) (lf 10671497359)) (node (lf 93089501971846011145191444) (lf 123155772080156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116066455) (lf 1044920335768289302) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358772929) (lf 1153022670682914852) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1237015) (lf 963886879429279828) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 98967589650476) (lf 516147) (lf 516147)) (node (lf 1585320401457348688) (lf 936856480001851419) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506491)) (node (node (lf 10551960982613777399822) (lf 100065222246416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140750441922748) (lf 7822320306140008218676) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257863) (lf 135249057988616) (lf 15638257863) (lf 15638257863)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 734172510832263184) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 6715317487938654404632) (lf 11611185285) (lf 11611185285)) (node (lf 8412670170696942895236) (lf 8265096208204882935862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444023324234301610) (lf 82472767504396) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490135177) (lf 774708756708950046) (lf 13490135177) (lf 13490135177)) (node (lf 8707709974640019669132) (lf 7084261378811794538524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223377) (lf 1071941932861472780) (lf 6510223377) (lf 6510223377)) (node (lf 17114783959) (lf 135250937036836) (lf 17114783959) (lf 17114783959))) (node (node (lf 79724190736521) (lf 954862087988478004) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633159703) (lf 8264925058224903012382) (lf 65424633159703) (lf 65424633159703)) (node (lf 761883) (lf 15973179502) (lf 761883) (lf 761883)) (node (lf 3178765) (lf 8560181070686570725444) (lf 3178765) (lf 3178765))) (node (node (lf 118209782145171) (lf 7822104113566684741648) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 123156845821996) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 1130534361642156102) (lf 1876163) (lf 1876163)) (lf 3293515))) (node (node (node (lf 4630814725) (lf 1144021517400522768) (lf 4630814725) (lf 4630814725)) (node (lf 11745419399) (lf 6641602569237720039448) (lf 11745419399) (lf 11745419399)) (node (lf 57729259986953) (lf 117661166649416) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773485231) (lf 129751902421006) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9887652990688889487364) (lf 954849988058832926) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 6641611578635998052380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 1130517865209397262) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985321) (lf 135252279214136) (lf 17248985321) (lf 17248985321))) (node (node (lf 15944596496403) (lf 963870386754863158) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953558553) (lf 105563719991326) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956932425629850) (lf 1130511269750145062) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408159) (lf 8781713142954398154832) (lf 3408159) (lf 3408159))) (node (node (lf 1261038683667218452) (lf 7822131135164449013776) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12684992669) (lf 7822239238048180518958) (lf 12684992669) (lf 12684992669)) (node (lf 7852630117) (lf 1130533264412213352) (lf 7852630117) (lf 7852630117)) (lf 3318163))) (node (node (node (lf 1543626759) (lf 864774695835664408) (lf 1543626759) (lf 1543626759)) (node (lf 15637880969) (lf 8264925054926368129048) (lf 15637880969) (lf 15637880969)) (node (lf 114912455598217) (lf 1130485978969063432) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986913395) (lf 1153035863748902932) (lf 7986913395) (lf 7986913395))) (node (node (lf 17043571204103) (lf 900814494413422636) (lf 17043571204103) (lf 17043571204103)) (node (lf 16308936883) (lf 7822239228152575868956) (lf 16308936883) (lf 16308936883)) (node (lf 12617996332616565440534) (lf 1044920335634071572) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2089087) (lf 134154378182736) (lf 2089087) (lf 2089087))) (node (node (lf 117108525703317) (lf 1144024269602144328) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526453) (lf 9371954882630858309662) (lf 12953526453) (lf 12953526453)) (node (lf 6376054815) (lf 1130512370469748792) (lf 6376054815) (lf 6376054815)) (lf 3309867)) (node (node (lf 10478164998020038606868) (lf 95667175669776) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292335) (lf 8265096203806836424750) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 78074452492296) (lf 1892455) (lf 1892455)) (lf 3285391))) (node (node (node (lf 1122313) (lf 711654507528044572) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 9371810764144247308312) (lf 1417261) (lf 1417261)) (node (lf 16040845521) (lf 1130537656016338952) (lf 16040845521) (lf 16040845521)) (node (lf 16443547829) (lf 1153029266813255702) (lf 16443547829) (lf 16443547829))) (node (node (lf 11745222795) (lf 11677491246) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025317) (lf 8265105201110486532124) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761493) (lf 1130538756467507222) (lf 1761493) (lf 1761493)) (node (lf 3187075) (lf 8560226090190170095654) (lf 3187075) (lf 3187075))) (node (node (lf 47832447000599) (lf 1144030862041055299) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564861) (lf 7084369473998944649260) (lf 1564861) (lf 1564861)) (node (lf 193520556818512) (lf 1130531062973005892) (lf 193520556818512) (lf 193520556818512)) (lf 3408193)) (node (node (lf 999903581552459926) (lf 7379562399781945344016) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 139650057355316) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 7305739390291907379208) (lf 16577781959) (lf 16577781959)) (lf 3391869))))) (node (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 352291) (lf 109960827043856) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 105565330604086) (lf 1630403) (lf 1630403)) (node (lf 1621353597059760200) (lf 7674728314962298044424) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9740205143287027277830) (lf 810737553593761820) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 59926403915789) (lf 117657945423896) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040648847) (lf 10403020812) (lf 16040648847) (lf 16040648847)) (node (lf 69826975260727) (lf 1153035863883120662) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 6420178585566483398790) (lf 963877534318641198) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424759956) (lf 6715389548831227346974) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101239497) (lf 13153894427) (lf 15101239497) (lf 15101239497)) (node (lf 3293443) (lf 7674728341350577111096) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546404981246148614) (lf 1144031966183538774) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564851) (lf 9371765739143089799212) (lf 1564851) (lf 1564851)) (node (lf 15101305041) (lf 1098986071620747332) (lf 15101305041) (lf 15101305041)) (lf 3195205))) (node (node (node (lf 7158066364012550996100) (lf 878301992559493136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 8264843990133075312664) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 8265042170506912530496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906717924) (lf 127552744914956) (lf 15906717924) (lf 15906717924))) (node (node (lf 9597722763) (lf 878300893987373086) (lf 9597722763) (lf 9597722763)) (node (lf 3154436111) (lf 9371657643955939688476) (lf 3154436111) (lf 3154436111)) (node (lf 5839167571) (lf 1130485979371716622) (lf 5839167571) (lf 5839167571)) (node (lf 140204310323383) (lf 127554489745446) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 936828446616682632) (lf 1008905279020490804) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107859607) (lf 98966650126366) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 828752501791981604) (lf 1810635) (lf 1810635)) (node (lf 3522833) (lf 1153051260133146692) (lf 3522833) (lf 3522833))) (node (node (lf 6715326495144419672198) (lf 6641530507245635469328) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074925) (lf 9371909854331165917228) (lf 4094074925) (lf 4094074925)) (node (lf 1892515) (lf 140750777180230) (lf 1892515) (lf 1892515)) (lf 3391829))) (node (node (node (lf 10000375941) (lf 878288798956634136) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 7822194189957278826520) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101424440460528091144) (lf 139652204838996) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 17114718383) (lf 101165002326036) (lf 17114718383) (lf 17114718383))) (node (node (lf 95117487743109) (lf 1144003926154002462) (lf 95117487743109) (lf 95117487743109)) (node (lf 532527) (lf 7822203199355556839452) (lf 532527) (lf 532527)) (node (lf 117112149942421) (lf 1130534357884059662) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105577) (lf 129755526299716) (lf 2105577) (lf 2105577))) (node (node (lf 46732801155093) (lf 1144021519950659638) (lf 46732801155093) (lf 46732801155093)) (node (lf 1405158271937314840) (lf 7822320294045380313118) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 761941) (lf 1044926383417786406) (lf 761941) (lf 761941)) (node (lf 3195173) (lf 1153051262549065832) (lf 3195173) (lf 3195173))) (node (node (lf 12416393365) (lf 6715389541134645952528) (lf 12416393365) (lf 12416393365)) (node (lf 8523358271) (lf 7822284274044454305838) (lf 8523358271) (lf 8523358271)) (node (lf 6778560549) (lf 1130538761970434152) (lf 6778560549) (lf 6778560549)) (lf 3490145))) (node (node (node (lf 4765048839) (lf 13087473688) (lf 4765048839) (lf 4765048839)) (node (lf 127555698213000) (lf 98966247473176) (lf 127555698213000) (lf 127555698213000)) (node (lf 8560226109437932765320) (lf 882790748243132424) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16309182643) (lf 108861718052886) (lf 16309182643) (lf 16309182643))) (node (node (lf 87420906365067) (lf 963864884029186092) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482805) (lf 7896071240443822080028) (lf 1482805) (lf 1482805)) (node (lf 14967038151) (lf 738675561106538518) (lf 14967038151) (lf 14967038151)) (node (lf 141304358953199) (lf 17181769832) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 117110136348821) (lf 14362894422) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622745) (lf 95669054717996) (lf 12416622745) (lf 12416622745)) (node (lf 1827031) (lf 1098979474550980664) (lf 1827031) (lf 1827031)) (lf 3424567)) (node (node (lf 990895282651873428) (lf 7084360451406527102992) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325151) (lf 7084369478396991160372) (lf 17114325151) (lf 17114325151)) (node (lf 7986864231) (lf 8559964864919107715080) (lf 7986864231) (lf 7986864231)) (lf 3309941)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 139647641436176) (lf 1400995) (lf 1400995)) (node (lf 11953940559313576148996) (lf 9371810780636921724982) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449976939) (lf 8560181037701221892104) (lf 7449976939) (lf 7449976939))) (node (node (lf 84122371432581) (lf 10940022812) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915460010125) (lf 8265105198911463276568) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978771065159822) (lf 882790748511567884) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13798732086116386258998) (lf 91270471270436) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1140973577) (lf 819754099167117364) (lf 1140973577) (lf 1140973577)) (node (lf 1499191) (lf 7895981169550786134046) (lf 1499191) (lf 1499191)) (node (lf 1745049) (lf 13288824902) (lf 1745049) (lf 1745049)) (node (lf 3449251) (lf 8560181064089500958776) (lf 3449251) (lf 3449251))) (node (node (lf 87421443301511) (lf 5829855753602429288464) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466539) (lf 8265006130714777223212) (lf 1466539) (lf 1466539)) (node (lf 1153045214564942032) (lf 936857584546742342) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162439))) (node (node (node (lf 2483101701) (lf 9663963152) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 6641539518842936737816) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 139650862661696) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307833233580) (lf 6124994650483552600078) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7453250302387237781643) (lf 864780749256523806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 7084324429206577840156) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295916691) (lf 1130494775464869902) (lf 14295916691) (lf 14295916691)) (node (lf 16577896681) (lf 17181229094) (lf 16577896681) (lf 16577896681))) (node (node (lf 114358941221000) (lf 1144021519816441908) (lf 114358941221000) (lf 114358941221000)) (node (lf 9076653869361651925142) (lf 7084369466302363254814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 1044925283906158628) (lf 1827019) (lf 1827019)) (node (lf 3424537) (lf 1153035867104346182) (lf 3424537) (lf 3424537))) (node (node (lf 7896026205551489900678) (lf 9371648630159615164432) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499757) (lf 98967723868206) (lf 499757) (lf 499757)) (node (lf 1990851) (lf 1062963871671484496) (lf 1990851) (lf 1990851)) (lf 3408215))) (node (node (node (lf 13221666949) (lf 810737553325326360) (lf 13221666949) (lf 13221666949)) (node (lf 15637733541) (lf 6641611576436974796824) (lf 15637733541) (lf 15637733541)) (node (lf 14027399367) (lf 9371909876321398472788) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 127553281785876) (lf 909421) (lf 909421))) (node (node (lf 702640716170477700) (lf 783720904101576748) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 368657) (lf 6715425576528734748700) (lf 368657) (lf 368657)) (node (lf 16443416725) (lf 10403086356) (lf 16443416725) (lf 16443416725)) (node (lf 1153056760913526968) (lf 127556637229126) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 83418980840614172431630340) (lf 12885450816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416639157) (lf 123155906297886) (lf 12416639157) (lf 12416639157)) (node (lf 14832803997) (lf 1071947981182058534) (lf 14832803997) (lf 14832803997)) (lf 3162407)) (node (node (lf 253979) (lf 7822194185559232315408) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 8265042160611307880494) (lf 4228243487) (lf 4228243487)) (node (lf 15638241445) (lf 1099008061853302892) (lf 15638241445) (lf 15638241445)) (lf 3228003))) (node (node (node (lf 13355786375) (lf 963877532842246168) (lf 13355786375) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 100065759117336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663115) (lf 936833943771676680) (lf 1663115) (lf 1663115)) (node (lf 7852679221) (lf 135249997512726) (lf 7852679221) (lf 7852679221))) (node (node (lf 96216999387271) (lf 878300895061114926) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864357) (lf 7822320292945868685340) (lf 64325255864357) (lf 64325255864357)) (node (lf 16577650839) (lf 891797948437413910) (lf 16577650839) (lf 16577650839)) (node (lf 9408965512754617893054) (lf 135255903092846) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7822230218758660702340) (lf 17046986878) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515673) (lf 9371729710346070769708) (lf 1515673) (lf 1515673)) (node (lf 1826975) (lf 891820483057057819) (lf 1826975) (lf 1826975)) (lf 3326265)) (node (node (lf 10551816850382935736334) (lf 8264952072126085890064) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115624304824) (lf 8265006135112823734324) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986798631) (lf 114358336749576) (lf 7986798631) (lf 7986798631)) (lf 3277175)))) (node (node (node (node (lf 1204359) (lf 734170311808974864) (lf 1204359) (lf 1204359)) (node (lf 10773348927598900822020) (lf 6346382606463792283672) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026937276696404162) (lf 117659958689846) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906726059) (lf 1153051256106614792) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268844169) (lf 963856087936163868) (lf 10268844169) (lf 10268844169)) (node (lf 1062952877763674276) (lf 6420178592157042720796) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510223433) (lf 1130517865075179532) (lf 6510223433) (lf 6510223433)) (node (lf 16577880279) (lf 114360215797796) (lf 16577880279) (lf 16577880279))) (node (node (lf 5435957261) (lf 878307492533633076) (lf 5435957261) (lf 5435957261)) (node (lf 65424767508519) (lf 95668115193886) (lf 65424767508519) (lf 65424767508519)) (node (lf 1008923978503880856) (lf 15570526312) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3211529) (lf 1153035866164822072) (lf 3211529) (lf 3211529))) (node (node (lf 118209782161559) (lf 6715299469142098378768) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056363) (lf 9371846803936382615596) (lf 2056363) (lf 2056363)) (node (lf 1892581) (lf 1062958374113345606) (lf 1892581) (lf 1892581)) (lf 3342663))) (node (node (node (lf 4630618117) (lf 1008895936393117712) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 8264852997332330070040) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 8265105220901695832128) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523735143) (lf 108861181181966) (lf 8523735143) (lf 8523735143))) (node (node (lf 24740957921293) (lf 10603749406) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071952929991475342) (lf 7895981168451274506268) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8929188018558074372242) (lf 891797947900542990) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249001657) (lf 127555697705016) (lf 17249001657) (lf 17249001657))) (node (node (lf 14161207443) (lf 900827140072210486) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 7896026205547059920926) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 140748495478820) (lf 1728667) (lf 1728667)) (node (lf 3490077) (lf 9003056057440805912656) (lf 3490077) (lf 3490077))) (node (node (lf 31337759301653) (lf 7084261372214724771856) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559197) (lf 7084369475098456277038) (lf 12953559197) (lf 12953559197)) (node (lf 7852597349) (lf 1098992668690514000) (lf 7852597349) (lf 7852597349)) (lf 3391835))) (node (node (node (lf 1543577607) (lf 819738699561877528) (lf 1543577607) (lf 1543577607)) (node (lf 12416491657) (lf 95667712540696) (lf 12416491657) (lf 12416491657)) (node (lf 128106595147913) (lf 698136016694919176) (lf 128106595147913) (lf 128106595147913)) (node (lf 893033) (lf 17181081620) (lf 893033) (lf 893033))) (node (node (lf 774704907479523460) (lf 878300894926897196) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 92487031301390908245950482) (lf 9371756723147742019612) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426781003799) (lf 1130511268542185492) (lf 65426781003799) (lf 65426781003799)) (node (lf 208914994790492) (lf 17181491270) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 117108525670547) (lf 1144021520621748288) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639129) (lf 9371900839435329765406) (lf 12416639129) (lf 12416639129)) (node (lf 8523620447) (lf 140754334040102) (lf 8523620447) (lf 8523620447)) (lf 3309863)) (node (node (lf 1269899) (lf 6715398548333900709904) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 123156980039726) (lf 12953575599) (lf 12953575599)) (node (lf 16443547845) (lf 1130538762775740532) (lf 16443547845) (lf 16443547845)) (lf 3211625))) (node (node (node (lf 11208417415) (lf 1144003925751349272) (lf 11208417415) (lf 11208417415)) (node (lf 11745452171) (lf 105563317338136) (lf 11745452171) (lf 11745452171)) (node (lf 14966988999) (lf 1130533257969762312) (lf 14966988999) (lf 14966988999)) (node (lf 13724904574675183108148) (lf 1153022669743390742) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11745239183) (lf 900815593925050414) (lf 11745239183) (lf 11745239183)) (node (lf 93091568025198314593337364) (lf 139648446742556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 1130531059885998102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248821441) (lf 7674674288259443916838) (lf 17248821441) (lf 17248821441))) (node (node (lf 17044108140563) (lf 1008922875703066708) (lf 17044108140563) (lf 17044108140563)) (node (lf 516123) (lf 7822230229749414133804) (lf 516123) (lf 516123)) (node (lf 1585320401457348688) (lf 936856485035114564) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522875)) (node (node (lf 86441664369572064459407374) (lf 7822239221555506102288) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140750441922744) (lf 7896107282434980642868) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577847527) (lf 17180983304) (lf 16577847527) (lf 16577847527)) (lf 3187075)))) (node (node (node (node (lf 1335435) (lf 774708755769425936) (lf 1335435) (lf 1335435)) (node (lf 15369347237) (lf 7084252369413516525592) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276495052932) (lf 8265105215404137693238) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 90169349013516) (lf 1941613) (lf 1941613))) (node (node (lf 7379382255801213173892) (lf 783715955963707422) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062952877763625100) (lf 7379409283991684235292) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206729) (lf 1130534357749841932) (lf 15101206729) (lf 15101206729)) (node (lf 17114783927) (lf 17181212708) (lf 17114783927) (lf 17114783927))) (node (node (lf 114908697059469) (lf 963869287243235380) (lf 114908697059469) (lf 114908697059469)) (node (lf 93694038668630720082395158) (lf 9371729702649489375262) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778323) (lf 16846274670) (lf 778323) (lf 778323)) (node (lf 3195149) (lf 1153030369411907652) (lf 3195149) (lf 3195149))) (node (node (lf 100615985488007) (lf 9371630615761105649680) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575925) (lf 139649520484396) (lf 4362575925) (lf 4362575925)) (node (lf 1876131) (lf 1098987171132375110) (lf 1876131) (lf 1876131)) (lf 3342667))) (node (node (node (lf 9463472261) (lf 734172511369134104) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 6715389545532692463640) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874309) (lf 123158724870216) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943791) (lf 130851414065166) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720907) (lf 963857187447791646) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362461229) (lf 6715398554930970476572) (lf 4362461229) (lf 4362461229)) (node (lf 12544308438262509879364) (lf 1044920335231418382) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2105589) (lf 17181376568) (lf 2105589) (lf 2105589))) (node (node (lf 29139004465171) (lf 963877534855512118) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953542169) (lf 7896071241543333707806) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 891803996086911014) (lf 1810525) (lf 1810525)) (node (lf 3440927) (lf 9003074071839315427408) (lf 3440927) (lf 3440927))) (node (node (lf 1261038683667218440) (lf 8264852992934283558928) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564735) (lf 7896026214343152943150) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 1071984265065775208) (lf 7315693637) (lf 7315693637)) (lf 3375457))) (node (node (node (lf 2617368583) (lf 878307490654584856) (lf 2617368583) (lf 2617368583)) (node (lf 101166211170440) (lf 9371729699350954491928) (lf 101166211170440) (lf 101166211170440)) (node (lf 15638012101) (lf 10402988040) (lf 15638012101) (lf 15638012101)) (node (lf 7986896979) (lf 8707908119275567382548) (lf 7986896979) (lf 7986896979))) (node (node (lf 25840603766799) (lf 11543085091) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282388627) (lf 8264961085922410414108) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672278) (lf 1062934734143586324) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1720444884563640382) (lf 135253889826896) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 99516071190661) (lf 14228414548) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288703129) (lf 6641611587432091074604) (lf 106115288703129) (lf 106115288703129)) (node (lf 8523603999) (lf 1130517868027969592) (lf 8523603999) (lf 8523603999)) (lf 3457325)) (node (node (lf 10478164998020038606860) (lf 7822203192758487072784) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292319) (lf 9371900848231422787630) (lf 12819292319) (lf 12819292319)) (node (lf 7449944167) (lf 81372987424776) (lf 7449944167) (lf 7449944167)) (lf 3482023))) (node (node (node (lf 40133852274697) (lf 878288799225069596) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315234859) (lf 109961363914776) (lf 7315234859) (lf 7315234859)) (node (lf 16040730767) (lf 1130538755527983112) (lf 16040730767) (lf 16040730767)) (node (lf 16443416757) (lf 1153030366324899862) (lf 16443416757) (lf 16443416757))) (node (node (lf 96217938911367) (lf 13087653934) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915996881045) (lf 9371909845535072895004) (lf 103915996881045) (lf 103915996881045)) (node (lf 1843415) (lf 11007123492) (lf 1843415) (lf 1843415)) (node (lf 3195139) (lf 9002947947960004640806) (lf 3195139) (lf 3195139))) (node (node (lf 30238650327059) (lf 1008923975214694486) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548467) (lf 100067101294636) (lf 1548467) (lf 1548467)) (node (lf 193520556802128) (lf 1062957274601717828) (lf 193520556802128) (lf 193520556802128)) (lf 3440961)) (node (node (lf 999903581552459918) (lf 105562780467216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 581699) (lf 7896161325630509187124) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 7674674271766769500168) (lf 16577781927) (lf 16577781927)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p27425 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x45404150839f464142840c6130c4d1f6e3ed871a9fc7191c7f14fe9a03a0202229c07908a51316262853c890b121429e47cd880e01e427a842e8e5b0f1c248c5571fd1001e2f3860f0d221fac3f987f90ef21f343968595000e061a246c48d0a5e1242391c5c3097a19da2e6c7f70e45117e2e6845ea0ff158c2c7445f899a117a3b8c80b0ee20dea833c20520cd41f63bc872ca0f717247cf5079862a41a283bc1c50082027a83ac60d013d4196033906520d141ce3518330a0cb41943ac441d880a10723c9c0e50e4a1e4a838c54f03c941be1c082b28e571fdc395502b862a08da7eec4050096106a043c205010d1fa6098818688a717d420384531fb917a62f484248f1b1a542d945ef8ff21f342ca44f189e21e32044c7f70fd1021e2f7902a8003021c0008088a0db0ff4018841088bf101422f506b8be24052349c7330e791a3e13c839a8b231a4c2c8868e88bf013c22f5069840a17c411b445f88be1072833c2a7046941963bc879720490d0e1f3857103f90c3618a82f106860c3282ed05d0eb1418e2d486488b6b16d430344e989d2139429e50618c0e400c3ea505f855208d282ec7790f2e1092330c6610bae16ca18ec31d0619416e2f684d9084d1c663de8718866717f4037842e86630cc41c383328ed3080c3b4430d840a0c3282cc1ad0356003c07a809e8ea71d4c392c7ed0e49415e2d785a31fb94156007800b034d414e00581a8861b1794031823686130c341bf83089f6b15842c741af87ca3ed20d5c1af002e06aa318cef11d3e0bcc72b462d826605a22ccc6310b3218b23afc7df0ebd02b62488489015a041a828c5e30c0d413e2ed822c898f131c29e504d81f6009a825c3dd0655412609981a8a08f165c2cc86488fb71de43ed50458ba63e7a821c6070dfb1bf43ea42878bc6179477d4215840600d41438214a083029c083503f814e03423fec37b0ffa1fea81ec3d71f7140ee2918527091140e61b583f68eef204c1bd87850eed40de1919035901e1d9e3fa876683ff0f8c0ff41e983a207a2819c36b07dd40c605380cea05f075c0e880ce895b12b433447e38ff21f8a816c20f04e6009a80ac05b202940ae18b8236a0530f5c1f750278e2a1bf637e878f084940962f8842587fe10923f2c7dd0fc9408e16c839aa0430e0c1ca8294a03f08342fd85b2a03b3db438a501b826e139425b501981061d1e3a387f90e2d405e7b687d4a02b0ffc21280830f1e1fdc38a5013888a10e46365011897e20043d4c7f50f51403e3238107091540362d986d30cca14f23fec80b0ee11c363fe870d20171f042bc500987460faa803c5430dad103e1fe840ea00b1d14801c7f70f1d400610182149fff01ac04f4ffd80d201bc24546638da6198a7fdc3fd0b7210fc20746638cc614f23b4c2ed0b7600e410b434386861d3c3fb87689ff309c405581069c33386408b810d1c71386670c81131c49035e2b883e70dd9034e069800d01ad3dc61ef8f709fef1b442b486a90dd53fd60e783cb02f207ca7f9c7c70f921e020fec1d303f93fbe2b18fee9fe315042ba4fef8da21bd47f6c3db0dd90fe626f81738e1e1cfa0b6c16d001e05ca1fbc3f906fa0fda380c04f08311bfe00487010dfd3fae36886950dd614b43344fe98af63f9e3718fe590121efa397c7f50e5d3f8e1f286ee9fc3173420b4fdf8b7608527e3c4071f8d3f76276842e9fb70b841cd4fd985b20cb27ebc7f70fa91bbe36886ee8ed71f743b5441f880a107a7eac405041601440134fd38b4a165c20f47e78ba6105a384cfcf0c0d13c638487e688ef11c423b84f10a793f466638cc50a793f3e7e487d69f9b176c028841a9f971ef43c64fc98ff21d1a7e3c4ed089e10ba3d9c133009a0c040b740af83ae02ba39dc7b30e753f1610e80268e8711ec23c82b88e271d0c2bd87130f953ef67de873a9f8718cc15c45ff8f7e15ea124c6d1049217ec2ff86ee9f8308341244fbf8266069a7a8c54d1ea13ef640587be9f7705940ab80269f7309c415c41e78a9e079a7dbcfab0af507fe2b781d3020a07fa7dac6d10ada191c3764fb3841a18041244fb18f121c863f687209f5307447d4478b829e1e2c394c7dd0e511e1e3fc87869f5f1efc3d6c80b0f593eb639987c09f573d9c3e047b390161fea3d8c7c90f651c3e38787b09f530edc0f44fa78f1a1ef43a64fa5876a3e2a002c005000216e420786071f471e1c3fc87d69f430b4416389da9f3f184c3144f9d8ec61fd44004f9b84e20ad27ccc71110093e5e058861f1f153dfe1d68f7e9f2b20243fd4f93876a0fba7c8c36907dd3e3e1af8f589f1b083c108839a9f1709c414d4f899eee0faa7c3c77d0e671ffc399475b8dfa1d6c1374f8584360ee414a4f838812102c29e4f81894e137a7bfc54b0c4a1b6a7bec2d91ef709c41dc839a9ef307342a581dc93970b3416889ca9eef3d9c3be4f758776056c7a74f738a961b627b8c1d3032207f27b7c7451edb1fdc3a747838e261e0a7b5c133004d3da60e981fe9ecf1ffc3fe4f658ef63d8e405873a9ec320443a0c7c90e81202640588089ebf02c414d4f5d87de0dfc1964f5b86ba3d661d983ee9eaf0eec1824f5587720a5a7a9c80910161dea7a8c3bd03d11c46388873683cf07440ae81e69e9f07440f34f4d839a15141d181dc8aff073c2ac83c503e515f62bf85190af9) (q (ReplayFast.packedGroup 6 0xfca8a7c3b10a96187c36d514d82b60c1a8a5c21b060945263358306a28f03240f1514589463ed28a1c13b061145060b08306a27f01cc013513d8ef215d289dc0f720790fd61ed86f307e944e62b28f70a2531a2c16a9128a26f0f541aa83f2a23b0f8c88e51359ec207d27cec14303b90bde7ce82f6a2670e3c14b513187120a5a0f0c0b103c144be0b38f4ea25b3e5436c512b8f5212fa894c7770dc9449e1eb83f4a24b0f5c15c51238a9a429a890c68b0dc1447e0a681e0a23b03cc3f6511b86d20fda3d8c7b11021446606481e8a22f0a5488ac2750c4d3d661ea83491eb1444e0ba91118d060cba887c23b056544362a681e8a2170f541a983f2a213171c86f50a18382412222bc4572141441e02a810f010143760dd90dd0e8e00027b5c0711ed5406686f81152031441603990caa20700bc08a901921e9440608a8000969312f45a450ff8bb611647ee50fd8bca181a273c5db09cd1e3e2e3878ea1f704b406950f98f5e136a87bc04b083143d62dd90dea1e70f547c750f18056405230dc61b04f543be29e8135096d042e01580550215139e028841c89c3139c270853ca1db11247ee50eb899a1c02242c5c521bd12062408484a0bf17ac82f47b98bd61ee2874c2ef0b8a085a873c2d9065d439637d871d0179438e17881b714c13ffe0e18ffea1c3017c3a950df806a0a0480050dd80760bb410b50db80c60c548474753814204343a950d3807a10d48698216a1b30b641ee832ea1af0ee47c550d587ae3d6a869cfc90fae4142868c3b507de1da61c4829a8dbf1ddc36f47098ed216ec38450cf8ade07f23c7c03d0822085c25c878ea19b17c403382a90fb9420e2dc90831825432e15890938bf63f02264c13321264122262c4c9098943261a983eea18f0f541f850c58af21e4e3ba87c08bd301842f482ab0f25430e16c8302a1830b8425650bf84f216ca85bc1c5216d42f6299853b091542ee2e49080a17316843134fb187b20fd22dfc5bf014200dc14280bd1f62103a85bc4b902d542d61f0839aa1671ccc7a650b1870207a2815c063205542be8019024a15b15c47b450ab8b72181a330c6130cc13fee2db8606982700dc7fd4b498b861042598cb31169205e46094b3182fa05ec59850a98cb63a5a381c70301c91d4e1538752a14f0edc7a750a587b207e2851c3df03f11c9616d81388e071c9438150a180de1f2284fc571040134b66958d2d0a7942762b781faa10f01ac3e9507980be421a82dc5e5046941662fc842e9fbf01843ef47dd8fba4092405c5d308351ffe09987d28ff3182c35c86c30cd216ca296c52d0a6a122a3fbc3dd06591fd605f80268fdf20347b38f7e8fdb15947b4475381ca1d4c11a47dfa04a17c415387dd8f2e1d6411a47298ade0f9c7b440098e5200223e9c1a9035a0f7c2b78f688fa31af41fb47cf8c0210ba3e4c5f5085d1f1e2a2857889a33e0c26847bd80e24162124c20d04911eee02a90868f7301648334661880a19823dbc3ff20b51ed603390788f0b080c7ef41dd839a07720f7c1cf03dd07d60e781f48433080c10c42178406085a0efc1cd03bd07860e681e083b707340ed441387fa104a0fbc1cf03ed07ce0e781f283e3073c0f84239840a08e2118c2050461109e1ff8426846b081411a4233840a08ca214c3ff08511ce63c287388e4f1e14393479b8f921e6a3bcc7c90f8d1c2e3bc870a8edf1de43b7471b8ef21c6a3aec7bd0eb91c1e3de87068f2b1ef43ca47998fbe1e623b1c7f50ec51dd63ff87748e0b1ffc382479d90161e723b2c80b0ec91dce3ee87728f471f743f747618fda1d82254c7f909511c7e3fc871e8df71fdc37d45958fa616523d0c7d10b291e7e3e785948a431ee4290479d8f6a14823cdc7bb0a411dd63db852089531e8425447738f4612a2235c79f08d51d863cd846a8ebb1e74235437b8eea0dea382c77306f50b5e3b082d684df1d7413740098e0a0022381c70300111bee37d80088e0f1c1c004470b8e16002284dc5a90c5141c60e890708bd301842f4505780f2415a834c06720d1413e105904e895b1b4c25642158b82085280dc40b2035409603390248e0310143804f9387ae3e4a7f6c6d11fd91f9e20287e69fc310147f04fc780f23f1a7a8c1d11ea104e60ea81388cd31b4c334427b841e09ea374c6d10dd11bae36886ea8ddb1b4437641e383a2078a0f2c1d103c907ae0e881ea845b082c1164419880a106230ec6d50c3910be203842e85cb084417244b7881612da0fdc1d303f508060e9820083f3074c0fc4f7387623dca20dc4050835105e20284169fc715b47f147cd8bfa1f327fbc3e11fed035e36880d69f6701ec7d94fcd880a3f32830c38f07120cb2211c5e307fe418421150998316009a849c0e7004d0a7e2a7816e846f17941029093046d0a6614c8381053d13ae293848e8667115420384eb06653f5e291852709151d3e2f1874f1fae414284bc5d31fb93df61ee8f7c8e6f1cdc1bd87c90ee91e3e173816e8eb31de43ac474f840a0ffc3a7878f046e109c18784d5035941762f1905ca12b178c37e5093a02e181a821c5b90bc6410a848c6b507ed1e9e3ff87a689a3198c29e8137096d131e26884c688230ff4208508f840a08da815c2050bca40aa846c5e3204d042e0858082a117178c212508981fa009a82fc20520bd421e2f29066a10b) (ReplayFast.packedGroup 6 0x744026816a9b5f31ac32d847918dd369e309901e9adb082c10682609acf07540e984ed035134de2f086069a4f174c22c841a998708542ce8ca38b56189a650c5c90c51326e2d0862e9917045c4e64215842a346a3efc057036a02022e0c3630605134e050810d017908561c1839505361f7c64d821518be17040228d09008a0104021828509a6322c66d81171b5d322e1c1839108c611e45c98cd9086a3374361830b1a6d134e3a4846308f22e4c2698c859a1e10d468b47498122273408b8d1289a7011402180410d86074455983830a560e4429b830b09a62dd40a68b988b83315402280430082322c32b8c990b821af465145c1990a322464783830a560e4429b8ca10616134c6dd4215842a195c64c86c7194516fe08c847f1929085664d87df0b82330c69382150cae11fc65f421580b60ffc08a82850052028432b85bf1af601440278d2f19ba080c10a87450e921d3437d87210e3202ec09e80808b7f045421b85be9a4f11e432b8d9299c711142438d9299870454142807d07060e5414d812f139917061428c9b0fbe00a41c1839505360e4466182130b821b0c6718d2700b6406421b843b1aee36dc027830b19b60bcc5ba4d27822a0a1403e8383072a0a6c4e68129090e349a671ccc30b82437c3a6871919361f7c014847919c64064085805b08fe32da671c3830d86170486f874d0e3204541428029072a0a6c693805b086e02046b68d87009e338c36681bb1acd35b6366838304260e441828d6d05de2dd26b6c6c71ad9349e3638da699870a143ef8383072a0a6c0ea81d71986349c7ea804d04421b0c69bc52b03a214dc2698b7515662e6433a814d19c5349e03e825f0d9234da661cd271936045414287df0052093c6e78cab0142372c6614dcf88fe196474b4cc380aa00a40418cc3220d372e38b871f0179349e12782531a4d36ee25e82f316ed36be04889cc9a970c9c82a4d3188f636ca673c559238d330e0dd81b919a2339c02784531a5210dc6954cad83ae074c6e74c9b8c9e34723efc1d503ae1f7c656820b004e47b466182851935330e1ca838b1b96330c15a8d4b055223fa661c24f0ca636ea656c383072a0a6c6458cc29937193c64e4c8b9916478c64d4c8b85020a146984c7598ea0aac1538d4e98eb14ec299852b0a6e32b41548fd08fbf0e0c1ca829b03aa075c8f38c751b5e47bc1058fd5004e101c8f48c8b1906323c649805f0fbe10d421b8c9904b631528f7c38b07060e5414d91e71b5e0acc63a91e923dd47c669d82a7196547be6458c8319120a9c14188d0a3db0e0c1ca829b198536be63a8383072a0a6c6d791e9850a330a6d7c47f0cb232526cbc09b08cd35fe80e808299bf0f141f54cc383aa075c47088e5004d31d61c18395053607540eb8c75004e082c6988c9b0502238263ac383072a0a6c8f38c9b18ea47a46984c759a96101c6cb85f1080a35fc01b859d045a330c6dd825b18ea045421b90149987352c2038d9700ce17c42028d7f086a337c66187950849330e03385f103ae074c3ab9079046a196c66182a11b5e373e090810699bf10146bf84071b2e10d43028d4b00ce00dc63a8267022a0bec17e808319be373c38b87871691479e0ea81d7041a009c202840723ce326c6bf8d97006e47a4698824d049e31d46dd8115088647ae2f19014a3d30a0447251e7a3ce0a0c47251e7a3ce0a1447251e79912093c32b8c98a3cb194c64e48d183aa075c46888cf004d478e1418c88a3c308ec1ab8266a3bf150c7c486da8eff0f0418f83eb0ece1dfa30cc6d50c3214f28eec5451f39476e0cd81a1004d47662ab81cd0a8a1dd28ebc3df0ad6068c0fe51d58aaa155c61c51d38a8a47028e8c3df032207e20c9c56b032607ea8e7c56b032607f28e6c3df033e07e28e5c54523823eb42bc51c98a8a47047d6857a8e4f1c9c3e551c783ea47167de8578a38720247b183d3232607d431980d9092547061d680b703bd46fe2ab85591685384e7908e13086e3ca2270c4e10915138e271853ca37b129c26151bb8d3e0f848dcc56d0dd546de35a8330a36b08f412f51b386ae090412f51b18c8e0ada8d7c3e505771a742b486ea856f0aec1c482b6a35b0574838518f8776463a8d5c69d1fc546a632386f8a34f08ec8d2d0610569468e1f286eca34315347ba519f901e1b828cec3d70569466e1eb8f90a3330db48bb46e58abe0f4c34586e4a32f0ecc1af83f2a2eb45d440051958c72464e1e9855f0dc5464623780aea31f056c0f15149827645228c6c3d71f1d418e2d19062a3170f541f75189826a461e33284b6a30b0ecc1f946e583061b947b081f6a0ff1bd483f4fc381b23f0a8a2c54d2289460e1eb918186c20fca7f6c56d1fd945fe37981aea2fb08ec15a517b81ee0ae28bcc6f307ed1b9e1c0837d06fe08ec15a86e7065945de1db83f2a2cb1534378856322c945d63d484c281d711bc0755173878e1b82864c3d5219145c6138916f81ee0aca8b6c3ab0cea1b628b5c7b109bd45a61a883eea2cf086c16d8302a2cb128c2c7515d818e45728b1c27101ee191c1f282b8a2c3086c181515f8c721b8a8aec0c1004d03ae07580aea2b7086c12f515985b20c1a20ec5d30839455e3418175066140d681a86e085ef0eac17b86d8a2ab1d9c39f5153877a454a257c4af02711eae39c87aaa2a7153488c515186da))) (q (q (ReplayFast.packedGroup 6 0x164c0bf86fa88cb0a9c4ee42378abe07d210ac43b19c5053e2a583b10db502ee7b283ea801300240a7409d812a321c0868115195201a462f4095812a02ec3a4875308ca321c2df810d08fe32a204ac0bb0ea6026c04a839503aa0e0c0eb809d004e082c14a8cab103d02763a480bb0ea6114410a8c57013a026c23284311036321c6848d171a1e16e462a83830716093412b8d0107de3414033882b067a08da62accff1a1200f42e38d1d221116fe2df8d168ea708541c1839501761d4c0218dae8ea707540eb875311a316742cf80268ea7085405d839503aa0e0c0eb8c85004e16ac3a9825b18a91d4e0eb81d5190a009c2d582150c56321c0eb81d5190a009c203821501761d2462b853b072a0e0c299838b052a093412b8c8f191635c469d85e300ce234462b8d3b08fe1d4c6594c8f880e351c6c985f100ce323c23f8753197d323e203853b072a14cc1c588d09917101c1ca838b19160ad46568c7511f210d40b84c8b880e0e541c5847f0566322c21a8d3f196e17948704c8b87060e2c47c82c707de2522642c215072a0e0c10585ad18a9315e2e9804508ba106a609cc851a11234615a8cad09251d2605d88d1041a304c64a8215191e184c1ca81d50706075c126829518ae1d24013859d0c55304e05d88d1041a47b41ca81d5070607441c881d71986045c12a8251049a0a546e58407004e0104048809501260c0c5038c8b087e304c66a89a31322050c4e24c8b9a5e0a046454dcb8cb635ec6978d93006e0a042e39001086634767d3840e99c310e421f8d70998702ec46882551985323e6478ce123ca3262670c0bb11a2323c1268dcb07060e5414a853b0a66122408b824d041a47b40ea81d7080e009c0488095140e3384645843f1a39372e6d986531b5533866708d829a3b0a046974c8f817609544684c57992a0a0474b4c13a152323a468c0bb072a0e0c1c581d703a6407414a8c131a3a315c15a810702122344655d1e7190d23468f988d098af304c6898c5721be32aa696c53b0a6614ac29b8c93050234b268ecc1318ae344c6e590df1a39372e6558dcb1a9f351c3298d4e9b970aa432d8dbe9a3b34041548d1c9957121c32d8d9298270e0c1ca901d052a344c10a8dcb1faa31d483d8cab1a4a43d43a68fcb208a304c8f84d25997e0a9c6a34cab9a4a0a9c6554fd5872a0e0c80e8295042a3f54865c59f21953f566898dcb022e0e2c1ca82b318ae0e0c80e8295017608540ea81d723da47a47ea802723c647cc1408d29087e34ba8f9c0911385478e29d853323c547b60ea81d7080a011401351e99a26372c08b8c57017607540eb8fd523da009a8f1d07b091d372e1ca8383203a0a5468982150a7614cc247907b1987196c64c4c57998610841c18395203a0a5468980bb042a372c62b90df23c647a421c91ef886635ea8f4c11723d247b604a8091140d47a608b81d503ae47a401351e3822e07540eb8045004e478c8f4d1e923da0a0404d881ea3db196c69751e991ba479e1408cfea3c70e0c1c884310872107469784cb099a0a046e18cdd06160bcc46a50df842a184c1c18395203a0a546504dcb884214ec299865b1b963262865c5ad0c5d42a61408d28a03b02ec10a81d703aa082c02180270b563fa62ea86269fab101c6874fcf86c6097a6e5d07b091136be14a859899f3020c80e905e99c319546bb4ca380b23fa482f4c7988f632fa0e3c1d503a2013417d81c702d102ee05d8d1703ae07541c1839518f20a5410582150b9208746518026994b00ac0188c8e993b327416382c3139132764e182cd13b13226250810698f3166410a4c6f869e0c1a635c02f00563222631c43708f2364a05dc215072a07541c181d7017616fc6318c671faa0a548224c6788f2319c221843d1b95319e635843518cd318e10a85bf0c2602ec1ca81d50706075c37f85d31faa315614a862e8dff1bfc22184451aed1bfe637843f18cd16fe3298d1c817731546d78c630b7e00ac08a80bb0dfe1d0e8f581708dff02ec62a8daf18c616fc0eb81d50416101c013804d022a0e541c5847b0e861bfc38a8f6d0e56113c3298cc500aa1eec6a786010f9e3f1c26a8815998a338467c87bb026206d46a78187061e3f0238fc05500ae3f1c65246ff8056440408580830366015c6b38ca482e3194c6cd40bb98aa36bc63185bf022a00ac0eb81d51faa08542ea820b03a2184c63c8dcb07fa16e423f8479196e028402a810b0e2e1e1c38f8411097218ac13e821d043602ec013817119b205040a688150dfd31e662a8daf18c616fc08a8c788b7f075c0ea8fd5191e194c64e80310b7d318e6d78c550ca63f3c6448c9d005e16fe23c8c9323d616fc6314fcf8ca636bc62a802b022a432c23c8d1c9b5f36bc6e7c65b192936be6d782150baa420432d86531b6536be62a8daf18f23f3c6e790a8a19747ac7e7c6050a7614cc29585371a5a440c329805900aa015c6cd8d3f196e33bc865832704d1373e87a91030ca61d3402a80570e3244040d98d6719f2121c6524daf8232045464a4c79805647aa631c10f022a320a62bc53b0a66122262acc550ca631e22f4c0a1021a17a262acc5518ce315c32d8c6e98af11e4635847f2086018462b4c5598aa07540eb8fd518c643d43298fc918f21f5c0eb81d51faa318c2dd90511b5d372e23c8d709b773f3c69b4db783aa) (ReplayFast.packedGroup 6 0x1e3e1ef82d903220d343c6c69f065d1d4e2aa87c68e93068c851474785b20ee48b043f987f207ca3a1c3bb03cd0026050803300111cae2ae817b03e5049e07a81268e3f15642bd84910f7e18cc7b1903d01b207d237fc56f0dd303d47b4469b8af217a67f286e08b9b0f7488745bf8ae20f9c37545bb9fe615ea29dc19107be0caa29bc38f06fe086c14b4533856a0ae4053913e889f0ee4227445b87720d9410d844fa266452a1c5c54b03bd0c9e320869b0dd1085e31d85b2842b1a6c3c6417187ce427a072c049052608b2069c7871f921e3a040c06b026607040d6402fa05e0252000c0d3000201bc0858d1b190a234431340018002317c085802f0102039404a853b0a66122c07b902e81cb074c29d853303ae122c655810681c733846c784351aed020662a802f821603940178d1b072a0e2c62b80e3010202540368069056605c40348ca882e301b46098d01054e022c4ed40e581a6118c072810b801600fc04a40e590560394817402980ce00a2072c53b0a66047424540e3824640ba069c00118bd027601e85c720010206084902f0139014e22d880a80030004017c6c71a4100a62f887dc800301f468d8053000210c484b802908861bfc6338214805300040298d1b0862425c03e81d103ae35ec21b8d93080e00a42df80e2805311046d584371b2600c421883950716002c023802918c633746df847b197e0ae402a802f0102328c38a8d470e5618043e78fb31f8e135418787e919e900be0d981b51ace33d2014c119021e31e46d540019a2e014c03e8d1b03a2075c00084070cb6042c0148031005e00b42df80d301aa05c407242158ca6360a0b8c5d321d9042e0b8865b0002042c23c8d4300b211e42438cbb021e35fc3dd410b82e2196c000821718ea042c02a82150487043c04142158e2a3db482d8d4e82e3196c0008171042a043c0854215890e11e40878cba82e3000420385bf00a6012432d807d03a2085438b87151f923db43958171090e11e474b878504fa43ea0b8c4070b7e0124023807d072a0e2c10b82b91f6609a4193860102e201ec3298db3102a113c26a87ce842f036408542158c02020c02a8171090e042e329810a82e3015438f8cba821714ec299852b0a6e34c47e840e381aa0a4c13140d39a5233542ea8293045a0bec133400180a6346c0718001005200c4017802d03a2075c06a82931a5233442e984cd083d00060e881d70002034c08480ce81a7196c00091eb1a3607440eb8d8f205e047c06a8cb704fa0a4c02a8d2b01061d1c3c240019a36184c0008049001609f406380d31f921e1467f40d381a61e448458d0e81a7075c0e9805b00b2015469f8cb70562041a000c049008e012c0e881d301a6042408587170106000402d805900ae06cc6b88cd91a5634fc67785b921ba352c6ad410b9a363f240858cd51a5216ec10b862b05e617446c3410b8f0e16e48f58cd91a5643745a48d5b0d8a367a071c05301c604240e8817100b6178c329902f01a600a4024827d1a6a1e14802842481c7014c071874281cb0a4c74b40e39a3600a4017865303a2075c69a829301a9014e04a80e500e6042c6a7809501ca01cc0858d1b01c60854121805300564792029c09500a6027404187151eda416c15485e5013a40546cd4243812a014c04e8c991a8e36fc0158cf8842b02540058753042a1d246c94215887a1eda085c0e508fe0254072807301c6027408582151b2632646a3802b20d5085607180e50216027410a85e3202a00ac6e7421581c6196c6c7410b842a36ac21e8d8e81cb038c04a8053013a346c12185d50bd2364c65b8c9301421edc08587150b9a039415590811b351ede21884431f9a35c22f4c09500a602742f4843d0bc643c42f1843d1906409c643440f8b72103a2f4cd1b197e326404a800b0e9217a46df82430cc31754840424381c60254029809d1a3631ac3a980830e2e3f241218d931a5a1e146954243813a31ac68d80e30ea647ac04a807d04c6090c03b809d00a631ac68d80e30ea6020c38a90030e2e3f2400c8d2f193232fc67a9109203217a43db8d7b0b8a36fc6e286611b851d4e810809500161d4c21e87498e9210ec6d547539b26110c6b8904502e11d2621e84371a4e35ea071c09500fa01ec0718262838f112440540e3812a01d403d807900a6027403e826701c611e40e38749198a194c65f4749990e1c547b68d4f0f761ee46df441d88923f320e3c4311f9a329420e8749088634ec67581c70f7633543ab87190fbd1d2620e8ca5193233d46a38d250ea5107665f84431965038e03e809500f6099c03a807900a6002c04e874901c632fc2228cba81c710c403e8d1b19c6111437f8cf3192a350c20e802b01420a9c26680e319b61c543ef4ce3993233d46a38d2500561d4e05080e30e2a071c3ef8cdc8e9301d403c807b00a61d2464c8cf5197e351c69287528e93014c03d807900ea196c65d8cf3192a350c643802b01420a9c3a44c878216321a661cfb70db532b67d586da89e313c43914c8f991e36aa655c11d0129323e8f78d92991705ac18548d183aa075c4684c8583aa075c2d585ad004d315603490bc905714ec2998ffd01291d4e015810b01421d2607187148df70e541c181d103ae033c0698049052d16fe0ea81d7041a01ec013459380b2020a071c2050b9a3db411a823101c6)) (q (ReplayFast.packedGroup 6 0x8ac18451fb9ffa1b8a8c8c277232147e6107820d056944d68c983d30abe44d28fbc5d50c5119f616c867d0cf63352347c6d50d1d191631f86450b6547d63199192a3e7067c0cc802686370f342af89db063607ca68dc6d31a35186e0238049061102ae055861aa0b70b2482d51f18e5e06f282dc161059e2db26d9c3df20b525a64b48db2a3df156c34587e9094e05f48b551ed8ff61b6a7e5c55f07a63d8c4048fcaa3d70c0c2ec8306a3d31a0c27b51e787be0cb2810c56f204101b6130826900da3f028f2c5d51f3d40160af9004a3c71bcc84151df8ad608028d9c3db0de6465a7bbcf771ee545b61ec8f68a2c315bc7b8515f8ff62024835514d839614140d851499f0e0faa89fc4a51dc10fe62ae83f8a26709c414b50a18a924282897d041001640c2890c18f2139434e2a483a3214305140ee4fd580d201b415946d7802600940b543f387b20fca2fdc5fb0c91174634181751fa905861b290a10ba20f5c16883dd181a0f8c5a083e518760e241c383b90436321418182970cd6187c0b08a7b208a1cf47b3867f1866151c36b50bf8a5e2ba606180ae8ba30b442e890be82c305840ad90d318662ba439c85470762201c36c51199b3e4272869c13b02b62ba434bc3b11ef117461b090a107aa0e241c383b921a6086c64282970ba20fdc35e826900da42e47e044b189621a5c16ec67b05b9434e8508387043632143e88260a143434c8504fd187a6157c7e89192a2273abc18b8ebe9c1b10d470650d386c2434a844c3d321113e761d88f9ca1a73e4c869510f85b20caa869c36521a50c2e1d8830aa21307f40388f68a1f70ee40b180cb03c543c63fd88090fd1437e6cf81f8a1bb148c2938492a1af174414c46df9ff2410414d431186221b7a869c2d107720fbc85fc2c9179542f601f809ea15b20343f44327801a041a10bc56d064e085c37650a98aba0f4c3f481831fa1345e1e78d1685f30be41cd46df87920c5c15686de88db09d423650158ade07f480a8f68a1470b6434f832ca1430b44616509f80d606b27bdc3b11ef5426630f86faa11309c41598f9b01b218cc8448236845308a42274f619ec2328a849c06d2125345e31c8d1721133d848c9464387ca190a841c69f0b7d41ae2ad8ca2a0cf032c14a505b8d46068c197504f82f20c8a826c17503f941162af8ff4a0330b646e28f7d0da64062821c3c1067a0faa185cf791ee604ec18542498ae20f9c12442db85b604cc181502f874a1b62813c6a90ddd40861c382db1b3e3da280ecfb3220a122280cc2d91efa0f7436a8cd48d4f19fc0b08308853b0ee414e83028c87190c31e86a6a02b062c6cf42238cfa088c184427984f211b2802c221061140060d786b51fc53ff667588129fd710ac2464fd593b63f467b081f29f97276c88981f29f8f08446974dc3878e370a7e1d1931f8608da7d3cf9907153e767b387330a960e2c36d80b10c3e435a30ec6470c393dee7b387331ef23dcc09d866b1a95373e29f8f749b971b5413a839a9b8b0ee4114867d0609345e2af8d169b871fec40387dd19d536fe0c790989b6725b40134daf845219f41844dab8cd632126cfc1012099366e2a586da9b270f3c0fa4d8f9ece1b6a081c1032111360e0ea82db1ef534fe2a583b11b06077207fc0ff1a7d361e113815f0611360e7cc8f729aff15c47b84d7b8aa214f26bbc15502c6009a6b8c1910f75359e1e183c51639092612480732159356e058838a9a9f1afc6424d4b84360c226a3c38f07020e546964a8f951e060c51b4d43871e0e041824d3f81f2009a69dc153004d307e5398c1f02f62ce2334c17d1cc50b7616e866889e313c401d4d378c4a2e7269ac2dd0cf63faa698c54b15e918761f281051f7111b6236861c9a5f0b6c01346a787723dec7c682dd0b650c2e335830a8d4b1a9c3524d299e9e34a40f44d2d9f1a42fc1cd4d2b878a0f0459c4d1d87863472694c04701a134960f48f4f008e40fa68ec3c11781346e16e839a9a2f037c0fa4d01853a0c2a67fc0bb1fe933e600e81ac99eb15c41f386ee85f70bec14c4cf38c8616ca352c6a50b6531562a78c5499df1a7c7f14ceb8f060faa635c3bb18d5338e0c1855d03e53386111826899bb152c8e04cdb85b208ec1964cd99efe152c7cc91c099ab16cc350824706590a761c7829c99a30be414e4cc58cda17ba350c6990d4216ca65fc3bb1e9d32ee10d8268996f159c2474cb3874a477a655c5c721a5329621c90828baf10d482141678cfe059a20bc5d7082d328e1e8915e993315547c04c8f8b6e34da071c0e3191d325604691b299270eec8a64c8787523e72642c3b92295320e02f90668ee7100c3b944a9880612a216bc20905ad09be103826e8eb7081c3ad476188021d82235c40108d51d76200875c861b06dc18649db8abe276a3f4c3cd0fd10e2e1d8838a864f15b41934c7980f2359a5a4c54722d900ee01d8b4898eb01ac8504c6f877a4462635c54f225d1f3e1ec87ec83cf0edc0f347bb8ade1eea072c5d501c901ee03d87ce98cf01448274c6387b2473a62acf4f03d2029c7dd416785b2059c63749db87a61b82468c3b10a961ccc7b381dd22923dca415c547028a0ec40ee48158476412a3f4c55b22411f7e2b183e10dd51f762af8f63101207cc18c86e08f770f8c08282008f73155c2bc47b78192463a3c8c1790afd) (ReplayFast.packedGroup 6 0x47763f586909ebb0d447ae50a3869e428a8c8c3cb251d0abe1ab82aea00b0d8c8024d318a8634c20b3c3bb02cd18fe1d491dc81fb03f48c842798c7e09e21cac3950002187c1c1829a8e9f019c3a7471f87a61c7a299d1f90a6513862b384e0a387157c8e144c980e213223fcc6090ff1330e2a18cc2a5a30e8c96845cb81ea04b2114c5cb04513f9e2ab8fe70af14b762768fbca5b70f1c1e183c117854b661d786d8a5af0eb40ef4cad995a15e296ac15f044e0c0a969c3a51b1d1a9e1b386a6a5a345240ef52cf8aae15642aa8b5aa59b150c2bc51c781be471a965c3c50e554b26399838b01620ee414d838f11a13d7e468838b071e3d7a804c3c520114b1e2b384929b27037c6c94fbd80f210ba6eecfbd0af5180630085b28233156439887331ec61f040fa81130af5041e0838ddd023238e26fecdfb086a37f2787cf09086e3c3a94fd29f083144f689e88108bd317a42bd52c5858a0b2c5b752c3803a003c06852bb84164aea960c5310a72122203fc07f037d4afe3898236a57b0e8c0ef52bb841e0a5a95cc54118514ade02d85d68c37186c81f52b58c3e0002557d2b5155e0b1455452b585960b0456052b38a822822958c21b06ca09a281ac3cd206a0c924e9c9d313c60afc50252af87aa0f5c7d952ad8a8a1504578529f80a24a7a34dc5570d354aae1dd8fc7060e0c141058d76a5530e9466f52a782ea4a8a8e2c3cf25451bee10586fa9937165c64d41f18ab247140f84107821e044c6f7400d801a002c08347cd8ada33d41f387cd03f934ee0238d3a8df7083412f40958df60252952c18325453ef67de81f2a54715648e281f2a16b1b4416c90b4a543057c0a98d9ea53f0ee4025804f1a01376e6ed8e25022a37ba6edc1170232376a94ec42f0b4612da887c07100e6443a94dc3bb03a234be7c68d2f07353aae15582a71d553f3e10d8fcea53315640fa52978ab20f1494ac57b1f7a07d28e3c3cf19cd12662ac83c5238d111e03f8499088d136e2aa84da99f3005467c4fc390123d8c13883dd1f854a4e2a78c6ea523025c092847f025d064e07a819283df0f3c0e781eea51f15740c181f6a51b025c096528b87be1bfa944c3c7078a2d72943c0f50e514a161be86eaa4a70f3c3954d9b87621ccc7b3838b1b3602c492946e98ade0f6437441ef9ec61d943b881ef055a0c7a941c23b22dd307e7ca86da874f0b541d34a8f951e307a193c069064e027a940c359047641842e651ff894a1232547d1ff151d088e1b28222a0cf0874833527f819649f60ac81e2a4f70f9c84182bb035949e61088023003206a419a527786c60884049825e844b182c049822504c90c8e16a83cb0645447e1d48549223d49d60e681cf15490abe0c682aea09b15bc82651418cfe4502939c183206d46161ae9184a4430ed41eb9220a2a30f648a8527187b2433a911c3dd2445499e1689266a4df2ecc19c8bc0a4db0e9436d51219b3e4484013500d8bfa4032935c3cb07a6308a1d3c26d074e1c127d8c3b71f61413e16a833b209d483e231907680db165c2ea806c902b0d6440a4cb78ace483c65b51bd837646f2934c5030949499e81c8c2c8ba30f7411d83d30abe20542e8832ca4cb3d9490b526386ae14ea930c35906593de674882f385e63de292fc1c303f9497610f82608cc3198414a525b87c215b4352863b0ddd496634f86eea4af1bcc89b5255876a0fd2929c61f05311a962b685b30d4a190437752519f2e1df2904c3d32411493e170832ca49b08ec1ee908889d7148c275524b84760f747cd51fb878e47ea924c451013d1dfe16a877ea48f48e4371524586de097a83ad07504bd1dfe19c877ea487007400780cea4833d8c4048fc2a07b041481e523f876a45a61eb916885ef19d42a3814705ed0bd619d82f4a31709c408285cca0670f5c819418987aa45a20c2c359076a462a001c1890006061291ed21b1f322d2291cc3b1247148ee19f9149190d48e6406881319d744a467552378a1e2f7291ac03f019d3e461ec8f90a4670f64819c3b5206548c60be9036a45f0b7c197522d87820f1c61142bd9ec6202411b919301b20af2915c55d18a50af631982bca04f0f84813521d8886181a2fac5f50b6546961ee823b06a248743a0881113b6464c3418633234948761a883d30abe08dc0f980d902ea48742e6522987c21a7c913c6f30dd545e61b59178a44b0d6475f521d871e20528dcc3e10d3e1bcc8dc51f1a3e21cd2894c3b124390abe16f881481570abc05543c9879218e42ad91289ebb08ec1ec8f5ca06f0f3434590370fd119e612282b2895b0b8433c84aca4473d8c4048fcb071e3f0a910c2711f2e203439e8fc2a43f173c14c521d8e663d9c7bc82f11ee50bce1798f72a4370ea42a4814d03b948663be921787820faa7cbc3b10a961ccc7b38f969f870f4c7e15215808205a2671c3cb19c53e5e1c58f970db5484e39981dca2ab1cd43b182f48647060c2ae832322aa07ca1f8c3d707e148460248047060533ce31e8cf2a41f124c21584a48c2b1854249520d801605aa905c01500160342900c55f07a607ca3eec3d30fb908de1e9823682c30d940b0505b8356398a0b0d05b02c24802904c3eb1eca411282dd05b240f0ecc81452058df2480e2cc8eeca28719ac8a1520185a20b3c5c751ff82fa05e45ac51fd8c66036415b422b82c6)))) (q (q (q (ReplayFast.packedGroup 6 0xac002805918d210c47e64059800a00ac18a85e50b724c0c3038c6d087e194c0438c7080570c5401581c7087a016482e42fd8b72110c83641c7862a08c417e8c57038e0d9403141c78cb636442fc81c685fb00ac3a88787062a0bf41c98445088635e21c9c3930cb635e21c9c031081d0bf611886c500563db43ea83150bca16dc90e8d7308f23532015c059062a08c40158445088610f41b2907920be0bf40318d7308f23612031c06318cd0bf66da8d91090e32f2031c051072e0e141c9402b862a08c401582fd0d823634018806285fb0c5401582fd0822016418a802b0faa417c83c8d85196a121c8578d7288230c5401582fd00621f5c3c3840e85fb16dc87e40638b721b4c17e85d90d0212e42088fa321f900ae02c831520be1074983841d062a315c02c82310bee018c846802b08a2132c32b8c8f0bea17f4072865b192d17f632d8db08beb176c36a82fd043618bc6e844cb862a016420e909500c7315c2fc8062883b016482f831520f2315c20e87d50fb21c6401584cb0bf217d423f8cb88beb0c5402c90950839132e2ed8c9f21da42bc6ce441d80b2417c62b8051062a08c412c8657083a17dc6938dcc883b195c83c8c570bb61b5420e85f90996189c775441d98ae107430144cb991e315c02886031fa611fc2658cc8872743fc693829a862b08c412c8d1884630c541188d18862b182410585cf0bea17f418a86d50da6315c2d983930d8e36a21c9c38d07261bf421b86b9065a1ed43068937062e1b1c6ab47b59aaa0e5c1c6860d09ea0ad46ea82a911f11bf63638d8c8bfb08c40028c730d8e32022fac6d50da6101c2fa45eb887a016c84a45dd8dfa3fea18ac3151ab2315c11886091ac10c5669c83151aba17746b0800518ca01642eb45dd800a319418a8d5d086e34e42f585f30bb917ae69c84f50bbb43346b244f58daa1b443248029854200a218ac6d50da6082c20382311ac2173c2fa4231800a1814133408788f231ea02fd0032115001602f80050862095c1c2838d0da208c40438113062a36a4230c58d084f0fbc37c4315886a342a118c05f0462196c68a423180be11e43298d1e838f194c6da4113822610e421f8d728227364421a8d78810f010c2ed841a80c7196c6c8405f84b63462002c25b000a018c02f8d9480c7001412d8da1049a42bc6a4405f800a096c6d08f6d04ae35841268d4900c633dc36986d102263304153805f190608c404385dd061e13d46e3411384b6093412b8005080e36847b68d611a921b5429c83990a6214a410584871b8217ac154823302260c5c8068dc6822737042ea864f1b79018e03187b5062a417c6ca823108c23702002cda120063db412b8005022641e42f281c719d2329c2138cfd062e41a41198cf10552121c67d44278666409467841c78bca436c18e8d6b066640946ae4113849a340a002c24d04ae071c3eb8787000a17742f281131bb100166d08f6d0da61b4400287bd20f2423c1878bb9084e17f427ac4f50d55109e8018f6d20be423c18786d30da2109c35585f7204a3672213c4d5084e34425dccda11eda417c12b8bb91962359424390af1ab92ee66d08f6d20be400c0438ccb1baa121c8128da48f7b00141268da120061ef42128d408f7b093412b81c70fae1e1c08985f90f79044e1c9838d049a095c199832d080e1b54369820b18ae16cc69e85d91aa600ec66984ed010100160028333049a044a22ac2c9133100161268005022734440338d02800b093412b800508aa044a3dec6531aa1115623d930908f6115432d8d5e88ab0c5c228c65b1b71044e002824d04ae36847b68d0320f2332c18b8cb0800b0e4c1c6824d04ae0cb46d08f6d072e1154159811308a241e41548cc70bf2315c0028cb488a332bc1558d510bf2315c0028d3c822708cc5dc8caf08a2026c6a2811313ad1156126825707260e34196845509da070c3de4da18faa095c126825b038e346262bc6d50da6082c20285db0b65118615384871981071e02186d50da6082c230840718ae176c2d985f90cae194c32d8dcd038e36d262bc4070daa1b4c1058c570b6617742fc90ab1a9b194c6c24c578baa176462b85e50cae353262bc6571ff63742230c397071a315c2308dd91bae0a841598da10cb611fc6a24da19ff600a46d086bf1b51375e6ec8dd71aba34e432d8d5f08fe3f7c6584dd98bc617946a04dd78daa1b446eb85f70c91375e7fd930b20ca375c35f8dd8a0cb0c5c87e85b920ca35ca985cd41260634f2230c0430bb61182984c65b1a891186230841a98af315c3298d9c98af194c32b8dcd2606361462b93078cb636d22dbc5b90b6e3622982c5f1190602767b7809ca60716e421a9050a6030edc0f152ff80ca136421444f185e213c297ec14523e2428297dc63909214bde24e80df25ed4be61d786251985190e3688642a5ef15642a19294a5eb156466152f38f024bc63bc87c6a5df051434b92ed9f5a1d4a913c3db244d4bae2b283d903f90c4631c8310a10b01a404f402b8056421210cc03d04314ba67b3814ea5cf44f48b94fe58ab215ec7f289da8bd3155c2f452e5892e1274503520d802e4832971c17907964a8a680c3b904363402349c6970d2607ca970cc870d261caa918c2d524614b7e1da90c8a51f3fcc2be477784da1ddc6515175969219d48ba51f9875207720fbc3d303ed) (ReplayFast.packedGroup 6 0xd2486346038766180a3a6c3e7239d1d2e04b81ca8e430b641f0878c8e3737f421e84431e091bf629b8c848daf3e1c0ee460385b20d241834601874a410a195c2d906920f5419545fd87b246022f2c4071dae179421a8ee68beb0d946a545eb893a20ca2eec3d11fcd170e24e857a8b6f1f042c1cf671691141e10d823b04f513d61f090a289a7155c8b94413901225cc8c988b8805f006c009802e847307442a68238881f00dc44643fb8c4a239218ad2df1f810c362918f4e813b0a0c04e42318bda4bfa102c17902fa2302101c56d244d072607b9280827f15641e58ddc827b00dc449411187c63da201ec037022208c409e8511007a22342a6813f080e34442c1413f807a08e42d585a5080e102420585610a7a4b042458649056213d4681413d807a0444204840b1a461444446854d0ac214f2088c1d1112500f6203803c806f101c0888037007b00f409e81211a1e10cc283413d880e344421a85e51a3104862c185b70a0d00f62028d0b1d9634242c14037880a00dc2038ec1022217742f28ec5083a15f43e087330d2e10f46f584311d8600f47b3814f1ee619ac09081c91d62070c732830d1d420bc409d824d1b360c2414288d68243187c019813b016210142038ec107f6006c009809f024238d414280610142103c1018707027e04f44298d011095080e10282030629103e3ab874d20f243d418acea1049a3a4a01ec037080a101c76081110bba1794762843d1bd63b0c218801b00260e2c71087330e72048c3e0880720ee027c2be8f731c92072420782f11d6100de08885dd0bca10c400d803d086e10d476c8df10bd63adc01b80b102460e2c83b87330e72393c3e088070afa3dcc178840e806f044401e84350bba17942188ed9086e37c42f58eb70036004c713803709a641dc7ff809f1c9e39ac0d98131062a1f042be841c862b0c54894878b0825134e08885e5007a10d471385ab0b3a134c13e82850c523b8a269c111007a10d42ee85e5086e37c476c81211c76389c01b80250036004c01084d30e421e2420987c10afa25a2209cf67062a3dcc2e184128bd7006c00981c9013e048c090825704a2389c71d8e991d4e0a04982403d822210c420385dd1d9a17947678ed7088637b420386b50d961afc76a8eb31da619742f085b903b2101c01e8e95049a3a8c2f584070036004c83b8fff1c960c3473345eb880e048c0908e2321c238da01ec407004a004c01e82ef21d21d2c3f287230cee42dc72545e5880e17943638ed68bcb179421b86c71bee1ae436186cd1de63bc475f825b04aa3a7c7579113007a41a47b790e88bcb10143638eca8bbb04442db86c70bb3101c20285d91d8210e476245d9886610fc76745b7880e101476584331dad16d62218e0c863b0c7434b458b840e0824382445191e622843798ce30576241a1c9c3cf25ed044622881110b160e4c4ad81d90b6a16dc72685150dad16de4bd81450a2a21d22dac1110b1611444bd923d081e12844ad458b8726141e1188d131a2a160c770445192b6141c228458587660b641a488d0897b086c14c4451822225b2212c4a1097904461c9857d0222256c3e08315084904461c9895b022210742be84510f811076012801b002600844b44111883a044420285850b16342c6848f82883b1014761439392b60ec42a5841d0726140c28885150a1a260c43a897b094e16d22c1c5890b063e0a25ec407081215bc25e45b5a1420514265c7350f52130225ec0f509150e4e2a584510f82140c1c944518e661094415851510cd10764ad841d084b14344b1441d92b6152c18a87c10a22140c4b68393872615e2208c3c707d5103e41d816112510e4e2aa85590aa6125420384091182122c07a849d10690c767cc814e862b1ccc7b38697097a3dca17ec66b027634fa11cc6d10ac63e0a118c58d1a4216342c085871a463e0a0e3cfa7029d04462028eca810701540888445010504561d786250a861b6a089c3b718a903961d88f89029d021e030908a80bf016c01681bb010901666888c61086e342a01dc1131afa10cc6d6402b8eb208e2002c005041600ac02f85d50076093c072808700b103966d686571b61021e32b865308f23732031c65d09e100160028d1080bf1b5436984070c0100ee32c865b000a00ac12786d31b2a36f432a84070baa369c6e04005800a00ec015824f18e61b5432b8fe918ed00ee01d80598056093c68c403b80561b5436985e3087a00ec20285db203e17ac36a85b50ca6189c6e6403b887a016c015824b007601646ac8d6900be088410d930300621f6438c8083021204540878c8d207e32c202cc05b0bae016202fc5d90da61a0425c93031f460bf202cc03b1b1201640d981bb0372335c67684cf0f65016601d8d89087a178c02d84250f2e1c6c04291010cae00b46488d8119ae0c04072403b887a178c02d85dc8057340c18a8231000a00ac1b28087007631a402c901300c631c202cc02b000a0c5402c87d5010e31b4033805e807700ac0028231062a01643ea8f6d20f231640438c6d00ce417c63d81c70bee31fc18e8c5d00e20dbc3eb87870b7210d43a781330d8a316c01d8c7c838f001462b85d718d1021e0158005062a01643ea8f6d20f23164243802b000a31ec3298314807710d401d40598056001402c8c690bb60c542f286d5010e16d43138c76810f)) (q (ReplayFast.packedGroup 6 0x2442088c3531f25038e1d9874e813b0f34248406781e6044202ccc1f232500a60148383005208e409e403b87f63bb2015c205037900a62d285ab0c92016420384090052158424582b101ee00ac00d80130a26144404f883312b6126c43a402b805e006c009802b0862144c366809f04be0014090402b8a22256a014c0590b4a16ac324863300521b1c20e802b0bd63b82015c4df080e102407b848b0aa600ec36683f680531074014802b0bd5016e1e98fe6807710742a1849e8057016420484070b56169432480f70916154c20e854309be18cc2098578805300ec2d5859d0c4e1694324805909be0a84203809d0d6a1afc365805b00523bf479c8f291e2617c40339025062e00ac3cb40298542101c202828700523c6c7968f0d1df616e418b90fd202e08ca02dc5a50b56192420e854300b2137c319840708120ac42458553082615d2014c029080a3c0477b8ef91dfe16e432e84f11cb2175c211805b00ca13546fc8c751ce5027679d86571e8100ee20e85ab0b3a189c02c8497013a1d4437c8059080a1ad435f86cb00763c8420285ab0b3a189c32b8f2280770fa402c85ab0b3a189c203803b1e52195c795403b880a101c02c80e3007610d479c8f131e6e19742d580590b4a192426f82a1080e009400d8409046a3bf4158823b1fae13844b381b109b23a0211ac5ed004a006c0338235062e1d543ab876b0f461e541a2869125fe06cc26a81a91d011d4620384051e4a3cbc21a8f3a813b01642d285ab0c920a8420384050d721b1c7928f2f1e863d0421b85ed1c2a095412d8f031d2e019c04e82348bb304ec05881da893f15e43df880912e63f9c8c9878c80b311f43a885d9093e161c203840512b600bc7c180590036004c289809e8bb316942d5864903fe107424a86330bb11e361e388b28ea316942d586490c6607fc2518495083a1766209857c8aef0eb414281de8a5700dc44c451b8aae1564465441388261efa283c005072e0e1414b44df880e10242b78105091511461db919a881f15042bc43f9876e0fba1c8c03d070710740f8c02500361e340f8857107ce0e0c379883a870725440f8928710590ca6079872883e31e34012801b07f2137c28381f1034e20d445c83830652217a1c1c56d1172156436884070812146c7b1877b0f7e114424580f707220e0c49a82c711e50e4648b82c711dd0e0e19d881b073e485a194c85910a621bc19c839f24ca338a0f8c1f1237509ee9658f6519bd07c62b9878d004a006c0f881a90d3e0f841fc8407080a1b2c363832f072209ec3a8851684f71b442b68f830a9e04f20f8c40b080e1a7c2b484f70a0e1e3427e86c70d96140c26f83f907061b441f08cef0ae6004c012816f081e05d42ce854303e2154413d81e30f0e0ca4091822d04bd103e20384051f063d3c609840e84f716ac010852b0aa20e6c3c3827a8707102c203856909ee05d43688409070613a429f81f1092a15f43df8f63117215fc4a841f1880e1024245857701b207c445a45778bb2101c2028ec31d9a10d476c45078f1a1b442b98025003610242838383077615dc1a78721035213f42a884e88aef1e3428383bb0aee009400d81a7106a1eac4134577806e210a283c78d0aee141c3d588668a0f16ac012801b00420f8434f834f0e423f6416c81a909fa1afc18383051b6e141c85a47ab8f1a0fe42038025003610140d38835040a15b436388470f56399c73284351cd5211e2038409080a1284233848b023a38747338e651cd6329473447ab926e1ed445a457786ca137c3c6802500361eac1f083e5034e15dc41ac407081615a434e84f6904f0814738481b916624d43dac54325c51eae15d81af00361e3401281a90e42137c2bbc577040a009400d81a91ce115de42f82c710990816102893f02f622b228dcff50f560f1449a44df80361e3401286f307b60aec0d491b909be211c45682051ce1137e37981af23720f6c15d878d0a36137c1e587b48a3721bc42c81831ce1137e2ac856d244e1a0c37983db05761eac39f8f630ece1c3c3df91850aee05ec26f851b0af115de49f904f1241114624a84510aed1eae7fa872b127d114629f87ab03a23e0a1fcc78d117215644b1856d11ca25b41ed86f31fda48a491382bb08fe1a0c22883cf12f6206c41388351fea05e41fc8f630a3617fa228c56d12da489c34186f3035e0f6c15d922912c622e42ac878d08a2213448388f31ec605ec1e587bf0aee146c1fc497b92c6156436880df079e07d47b187bf19523e0c29f857692db20b44a84963892a2392416c2d1106511461ed91bb035e11422f2c4050bca3b2a3c6c13d105a4a1c44689511172150c2ac870d0b5616743138543074a1b6c16383fb11fe0ef43c6488d87b62232494c037110920b628a8573105a1294472c56d080e006c2048021201e122246bc03710fd20b628a872911ca11fc44988d70ada0f9c92f8875105a041416488f891cb035c35a8cf491af127424b882c90eb101c20288751c2610d4460c43d1c0d224e36386b90b7d2236379919890eb101c2028f1b0b6a3ca2425c33d1cc51e4e3c98576907749ec0fe47d59fe60faa3dec3e705751ed61e788f28f670f3c97047ab8a8a224a3c6c0c91f151e2e11d835904c11e2690d87ab09851c6e38d8f0f1c011e1e0128013077a0324949816f03c51d462508d968e9f) (ReplayFast.packedGroup 6 0x20ee1eb8826906b12547da47f5876e153488687f51e9d20ce2b78f69221214c2416c555081d209e1b583f89037007400b874e8ff3427c0078ffe8feb4bac3c687ce8fbf155c386c5410e1a2d220f8c27105663e2c0f882948deb158c37a83db0dd51b5e1d186d700351f6e07b928c8f573d8c2bf47a3878e1e5e1cf854b24751e261e3869a8c8315240a687888c77190431d844c851b0a34148839a8e8b43a432e874501121a423c6c0a7008e004a3c3cf690eef0df40f4451b8b420d3c16c85a30b2e146a3b5c69f0fbd090e02a824280131a5c004838a8eab129c2aa84dc810b02143ed8c8e8ea3047c81f401380263daa089c01302251d3e00992aa8dab004c7e346a580264a82350c0131a5d19f6009929a8cf3004c69d4645802635da321c01323e518be00991208c0b004c6df45ff80261a922f8c01324b517b600991188bd7004c33e45e5802619122d9c01319e5085e00982168b5f004c86f45ab802640522d2c0132041040e00981028b3b004c6cf40ff802603fa2b5c0130c8514e60098d2c8a6f004c6a3453380264062298c01318a914ae0098532842b004c10a451b80263352278c0130d41138600991da89bf004c7dd44cf80264572264c0130991122e00987f88913004c816444d802616ca013c013004d1076022844d083510462a1855719590706208848903821814002826083831224302841d03821b5436885fa88c3129c213c54722e907066918411084e1184691841103824b02230c385071a1b442304427882208ec69181c1220a10446918539070a14c41c686d108c2122a0e0c385071a1b4403d84ff084d034e0228418808304cc0e0804101a5127e19c9216892718945ba44899a461b1c68c4425867a4822211d23d168d107668f86531a31104e2cf862688231b2c691440b808201ac0e0809e88130cfc13d440780260a6c14b80a71f89101600983dd04e20b647be8d8303ae0e549088027221e19e21c8c38f07020c0a1a4c013018a1fd218bce631bd206d472341f1802617546d3413d801e414a014c34d21b1004e09e801312a20c5c01481f105a220f218bc3c70a860e9417dc7b91fce1f047b3864f0db50b962a287b91fe6006a119c49d0af9048685987c0807b03cc1f18fb880770e7c19f83ea805f15ac0334029807a10740f8802900261be42f24029827a004c0178949084a004c0f8895711660f4c0148407094212342a180d919cd00be017895b0052101c01d84a1207500ee0f88573024231bc01d4121880e00a4250848d01ee036428d82e4805f15bc017403b8b56167431780130df200ea017c1f100ce10944ae88f9004b0f1c2a186391fcd006e1d184108027004c01e841d005200bc1c8851b05f6006c119802502420b92012c01305f600942d5859d0192189c1b690d085f7004c01283b50b56167418b80c90c4e1da417d4317880a0c5c1a4803d083a00bc1c8851b0af61efc4048025002600a420488cb194644ec4504409862e0d2401e841d005e0e4428d857b0f7e20247b18029080e1024209840b079e328c0f981f510f605ec06c92c7130d104e18b8349007a107401783910a3615ec3e087330f7e3d8c009871f10f63fd431f89471eb224ba205cf63080e1024486884d07a6470c3958567120d101618b8349007a107401783910a3615ec3df88090026226443f8ca30e3e22121a4c03d0a86107217dc013004a16ac2ce80c907f21e1c980862705f50c5e009802500521254203903b18de00942038029092a123407b80d9081212242b68553005e0b9646b852b12523d8411b402f8dd2009641982e5005e0092172c391062e0744012803d083a17ac1a483910a36150c2bd87bf101225cc65188fe804b004c1da80290b56167401285af07ae09c431385070736492c29b82e4869300f420e81f1069200f42f5841c869325cc1a484050c7223fa202c349007a10742a1849107a223fa1a4c013005240f218bc03d083a12742a1852b046a24a218ac3b51f2100861ea8020850f155c651423587a24bea00dc013076a466c00985a500360c52119c3d71f3508161da919a824300a47558928806f032414a402b82f204fa009c037002600f420e802b03e22262015c03d083a004c4418287092a08e2010c34921cd004e01e802b076e0c5c1438029080e009400d80130812102c0c48021094a1ba40d38121092608d4980816f0a2e0d8484884f68243159c28b4021876e0a1c01084a10809008601583b7062e0a1c012801b0026008411a930102de0d8490383ef07b23222015c3b703a208cc2a78f830242429c63582871f5208d4009859d045a04ec01e841d0a86154c18b8287092a009400d86e90ace1f4c2bd87bf0f863d8c39784cf10ce062401541218a9e0edc0108d2880570484102802b1cda0bbc73044058052101c01090dd1a510c5e18b8287007a0fee28a84a487070f443bb4345a48217fa18bc029062e0f5c8cd838122f50c5e88d86c706d2025c2d2859d0036004c1348267045a43cc7e042b1876e4322143c029080e1024244856f1172101c014848d01b21024244856d007a10742a18ce707a625ca11cc55725f108d60098021023e0342119c5ab0b3a18bc0028407080a0fec6cc8d331b02374c36386cb0d7e36f46b18dd105de32aa0dec439088a38120d8c547094e051c8ba413d807a1072090c8a71fea))) (q (q (ReplayFast.packedGroup 6 0x218a29dc69f11c1140644785010a7624742d887fd109e3d349778733123e1df43e08601081e243c2ac88d7114516c635788a30d56243c1e083a30b620fac97982e50aaa24ac3a6891e8d5f0e8c1e2855925e60fac2d8c33705a21844411453ba47a14ec2d846ab841a084493145b18a8a1ff44348f4d115a1ccc1e283c10f8222ec49c875311ae25d229dd23d041a0dbc29d912906721f0449c88b50ea625d229dd23d0746083410885b119be485c45d853b127116c61d1820b12221df2280c281111e249491e897685030a040b5887f0b6222620b5c50102d50c0e1dc83028b4f0b4440b416b8b4e21fc37885630a2605ac94286ae82d70044011820b0a2614240b586aa8d5f226400880230422082c28486c519151aae35d86b1061119a61a58cda8b8b0834107838322de1f422d3c88f0b4e0cdc43f83030b630ee406643038422082c17ec30505fa0c0a2d3c88f0b4e21fc1b3887f041619a44b745a790fe169c2d885c50d560d3c4b7887f111e082c334c3c70746152c35745c590fe0d94011801910fe17140d6888f0746082c44c83b90cd224f44c2854b07821abe44a91430dad19a635789430cd221da357c3c707460fac3bd88090fd22364324c62501c91716106834f12260cc2242c77b1ec6202442a428186ca21fa0f7c87f0df103361ae80cd06de18443e840cd841a004400c80230416007c0f7828111de03341b281690c921b0435b86c904c6027c21886af1ca6393c7228e551c3617146dd84848d5f221416588171046050c40e4649804600440b4820b1d3e395c4598e2c850307bc00880230416007c35781690c923a7c72b88850502035471646498d5e083410586c71ada098c1ac809b0c911b0635e86c11ad919261ae887f103e0b3432446af83de0d9444c837d06ba0834107916f07050a1644182851c51192632488dd11d107be1ae80110032082c00f81ef06ca35b43a786bd0d5e432c1c187f71d7e3a7c77682830c9107be0f788ce86eb082c42441ef90fe082c1ba887111d2249419f81ef06b22126748828311a907be43f892510e20cfc0f78829109123562d68d6d19423ae21bac81f06ea23544314285850a23b241fc3c1078620fc41488f091ab0cfc106820b11aa35b4131835901360b3446e48ed8506387a46ec8d911ba485c24b928e91ab1b343638ebe91973bb43648eb886eb0b3446a42f791960dd417b48eb85aa0bda470c20d04220f8493048cf86ba1f42461cee70cb63b82450c543205d22567bb83ea910f0e8c8a490d290ab08dc8fe9192909323a415f8908907f0f141e088a89053083410783e31269207e1cf83a111a907be492894110e234ac461839f00760b54204817924121dec4bf89890d3a07bc7f189088ffb1ff441f88688ffb221c44a891c8fa31f4416882cd103d1f4641482cf11b50e1645083848c93236c424833d11b10e164878931067e21521c1c383119e0b3447a438385860b1c46d435d8422082c1c2837d07060d8418287d106b90e0e32481cf07060e141eb83d507b60efc43f836b0ffa35b42af860d11c20b0c46a88e90756328c2a1912c91c30e141eb88cf121223dc463c3af0c4a125c66147fd931224ac3fe88ea913f150c96c489d8ab2364a440c1791ce1192649b838507ae0f541ed83d91146231c4548557113e231c44e85ad0b4e167c3148649110218e43128dc887070e141eb83d907062274161889e870723841c2893707ae0e0c16188ec87070ebc2ac81cf070a0f5c1ea83db077e19d43fe8903120224e416a83828ffb0ebc4a1890b05aa045413687fc92070e141eb83d512060b0c47849038ab2073c1c283d7110204543fd88090fd213f4481493790fe0e141eb88e905862422440c2d507560e0a1c2c36b11020e141f7435d86ba35b2497c62511c122061b5892f07de0e741d983b7126e23546b683f711020834108820b0dee1bcc35988e911d60cb446c83cd0aae152c488880d0f821b8c326c64d0af524de312892e926b03cc159492f80023e3449a83b707660dac2d6820d0022083c105801f1ada0fdc49786bd1942033408e8eb91d363aa477482b31c7a0bbc15388ec926b0834105836b04bd24be2d68ca1041638a475c83f71d36220c35e88d505de3ba2494c20f04220ed495d92b50735248619c82d5206d20fe427814d107d245e37b903890ff144c2cf8011004616c448c85090d0205bc43f8863028e257a43fc87f1ca522560a188949227083400c8023042206a48f381ac9173189471442ed9d3e3afc17688b892231ccc7b391291ef1243619c88f2920f16b42cf88ff877a23e631392ba8fef083410887f68df70dbc308c0970df509be308826e91e7366c90c42f39ece1ccc1d5912905e63bd2477c20d0022006410590751ad923961e283c7118d235e106821107be068c35183349197229c5a448b985de34fa443c145028e221a45ac19720e522ce1408884915b0ea491d48a7900e1e0c01d48a191420cec19c885a9143213c19e891291330044011821104160c14181867f02d5221646a884902862202441c28505023a6a43fc9190cea257a191c339064521ee049821d04bd01c603880791fad21d631289cc90df005400580ce90cf1a8c940485fa3e21a5a05dc0bb03e5216616c834d060d214e2a38774909b0f8c3f6484782f64a8a421c0f5213920f61f180f303f1) (ReplayFast.packedGroup 6 0x82e00884e083df004426f41e58022133a0b4c01109910336008848a804f004422640238022009a00fc1e303ca0df400cc52303f90046218801100320d74107820b006e20a41c1401983de10c2008c43106ba008c107820b03de00dc2d6859f041a0044131862907060f940b482b31106047445c4011819a10c401181ef042209741418169041e082c01b835d0022006400f86bd06ea14ec3a783848507083c10581ef006e16b42cf862905050846218820f041607bc01b820d04be0cdc2d6859f0c5224bc46541ef920e0d743e840cd88620d7437d89070fa1008e218835d0422082c01181ef07760d9436083048047167c2d68431120e18a41ae80190046033445788db0c4a0e0c3e885c50df60f7442d81a7126205e4746428384163bb474f828302d10d76483835c88631124218835c889311240b4827d0199112644585ad0b3e082c21888db0c52189444181c6886309f40b4429f853e078a20ec55704a1106e1e884d2861b0f442a184d284a3127497c424b8a863edc5a4424385aa1c120e1c3b92169043e0ba91e8810f0f9428040839ec62024900915713b5019610f913280a3099c0218260807301740508702805b206c772802d1d9200e421f8edf086a1f5476a4041861a07f201cc81b1dca00e402087f68073020c76a802d1d9200e46fa803110363b943ec871900ca014476f40658fb21c640418ed5005a01947644083805a3b2401c8df510364adc7724051810639042438050808300b4764881b1dca16e4828860700823b52032c0391bea00c4121847b1c81010640d8ee50bbe1daa01cc81b1dca021c76a85e300723ab40168ec9049a094474e8ebd00ca4c0c384804080cb39bc032881b1dca00b42eb8ec88073021c76a80391fbe3902043c81b0eee3b9202fc1c30ff1015621b805e805b00b402a845f1dc9015602a84590fed0156875802c80a31944777402d805a390401cc81b1dca196c76f86530e4100b640d8ee500a200b46fa845d0fed00b60288431005a3a7440d8ee51caa00e412180550e2e3bac7e485d30f0a09f47cf877e80ab206c32b8ee480a300b474e881b1dca01446fa80550cae3bac84b8e2b2206196c329843d1dbe3bbc23c8ed480a3011432b87fc805b206c7728e550bb60144019802d1c5637d41268ead20f21d5c3ca810f1daa021c76f845d1fb901460288df5049a01446fa881b1dca3ab483c87570f2a043c76a80871dbe11747e6410f8bb61072028c5db00a2206c7728e55021e11240dd8ebd04963ab483c87570e32164c218841a88933f3438a8ed508921fda38acfcd0862441c38a900300aa422a40dc6c71de51ff64058eea8fef196c76f47d588f21dfe3298eee8eef194c32d8eef08f23b7a3b5c4791ddd1c8623f8eee8083395402087d68ddb1a64170832e898715240a684c28daf07ec0fc85230eed18c6007800b0359061e0988319036e061a308c1d5099e0e522ffd2ed0c7d17f61e38557248d17ae13885cc8b8f1cf47b18f670f7e49b432c857a8a0f0d3c283428d800a0a32204c39f081116d61d985fc8b6310fc2da45a7867648c21f8c3b507e11696007881a8a6f0d3c39040878872021a10cc5c7043107de2af81f685770e2415d45338de21daa283c3dd0bd513be3f3929e88270e7c3bf439787c217fa036c5c900d90c0e1a785328453172411442f386ce4502177c2110b490aee1cb853685030f6c37982ba82d71f542bc41698ffa0c0c0b487fd041e082c20992bb05323d541ce83bd129a2464058888f050205ac1e18611039a02c4106820b07161cc439c88071ee60ba4177877105463a3a0b5c281111e082c484882305e623c20b4c169129a05ac3fe4303876a1bb20b5c5b10826141a0b4c7fd02d60c0c0b4833711dd05a6277816906fa0efc95d861f01c905a62778303041e082c2a581690c3e053c4028711071602c414a83b91232321c2d34169841e083415a81d907d20a04008802304160a647aa80b102d224641c58739100e3dcc33591a90c6113be2d6859f11fe223a181c20f041600dc447820b07460c0c40f83a30416083c41488f3103a22a2181c3370416083c01b882907d2083400c802304220c0c1c287f7209613bc0d44303866e0ee444c416b8ffa0c0c0b5820b041e00dc447439b87ca0e6a308c0110032008c00f92d10a8a25a20b5c20b041e0c0c01b8829041a366c376816b0e7a0df41dc82b3123203644118611107e1b5a308c35b0c210c0e1058907111e0e8c181833711e60b441ab8824860705ac447820b0606246441182d1106e0bcc412482387462432209c5ad0825207e66f8d9b0ef900de1de8036890b121466f47fd86ba1ff240ec3dd2505205e11b82ab23251ff606688da8ddb16b42cf88f88daf22a494c89408d8b10bc24646ab9d5638fc1548e328b630f5c49445018ac61bb2269c49d25f50cd631c8fd085e7223c48c801100460bcc0d9833f028605a41ac8e4685e7140427e8335041a0844179869f07c249e41ad832c85e71404179850f10ed0bce48c888f066a2394967828107d2082c269877d0b620d6c37c82f289a748e4371854507460fac89487c10caa15ea19ac919111e1aac1ef88d70a7616c419a86830d8a21dc1e3923909a51b163d1863f25da2612358c7c10ea50cd61068211065a0cd419b8175003621dc357c14310bd16c63be87330c7e)) (q (ReplayFast.packedGroup 6 0xbee0b9897905f6249a30ac0ed0c2918ee8e886110c2b039c0114427880622f421388a489b7073c26d45df87b20c0a26dc4010806150c86241f987c603fc0fc43538a8e185217dc3fd080610042a386750bbd044e0b9811310e621042a1817310e6155420183ff05f61a0c26d870f0f8605cc2bc887285f705cc43982fb06a60cac43c435382e621cc1ff840305f6136c3d7855507fa10043ba81cf1b46362c31d884485f70bec43c817310e61554321864506a519361db92568c8b05d41a188788c8705cc439855508060ffc26e85ed0e1e073c3e188450aea4a1c24e881885f705cc439855507fa100c1ff868b10ae0bec435861510a20eec1a7864302ea1d543d787a7098212fc09d866b22b1190e16c817310e60cbc1ef83538a2e211217dc17310e6059c42883ab06a621741e382fa8b3f193c7f3452f8c220f7c2a781f91ed2066429783490b3e178a308c0ed2399145e2018401039e43121a9c17310e6059c42883ab0aaa100c20083d506a621140e783d30f361b0440888050f7e1b8c266c64d0db50d4e1db80108657155420183ff09b618443878377233d044e321817b022621f40be888907be4132089c4d50b7e1554321835302f605f4089864507fa100c2008543074a431419585171a0e06dc2668ccc8c8b05d4458893307be433a195c403080205ac1bb90c482270edc0bd817502263d3c2a785491179044e0ba817b02260edc0b28047117a07a41ec8018822705d40bd817d0226429445b411382ea0cac089927111790cae0ba801700ea01cc322816f065624ea322c3fd07fe1334760463b889618ea321c5bf0a860ffc201855509ba1c3c3e185788bc707bc83845db8df2499a1a9c3530b7f05cc4b5435386a616fc25c84d50a2f05cc1fe83ff1a1a145c68345bf8a821b043df882c8a930f6400c90a686a7178c1a988c902e6262c2aa854708060ffc30a8549105a24b434187bf0f5a13740ba817d128a0f7c290c34f21cd0d4e2a3817308060ffc1a988c50aaa185441688a50f7e1eb426e817502fa14dc45545178896145a1a9c3530b7e1a0c2a386150a42152620183ff09b63ebc41643538de6151c30a83fd08060d4c26087a70f8220b4290c1730a42249a1a9c5470c2a05cc20183ff08020d4c48a8927074a155420790c50f7e1f2c1bb87ad0f06190a1a9c5210aaa0d4c207452182e60584943883886a7100c1ff84010f7e1f2c3d6879d0f0613741bb837302ea05f40db83eb0a6e24ca0b9c5db12e219140b986f507b60d4c35d917686a7224438185db0a421574328870906a605ec43c435382e6176c29086510aba1c240c1894507aa05d43528549039a19141a9910b06fe1bec19747098d4a15240e685ec8ca315743528549039a05cc37d86f48a4322dc2ed897102e61f3c2888fef0c7611fc29083ff1d99176e0b986a507fa100c381855b0e1207342a486c10f4a176c3288611098212fc0ba868b0276053433592eb1156180c45245db8e06156c2ed47098e06156c0b98891099e22dc2edc3d30bb6144c43246458dee05ca290c1730dee148429f88348a4305cc37b851112b212547da85210c891bee34186108c8b1c0c2a686fb02e625c437a868309361844418855d0c891c0e27f89648a43153437d84ff0a42156c4b2452182e61a9427f83fd0806100429087a909821c0c0ba92eb0e12225c43e851302f62102384c6a508060ff420085210f5212fc33584c1027605cc0a2814d0e121844345851310a2180c42b470989fe144c43647038d4a13fc32888970a26051443646fb839a2242360c4030802156c3ce46a58a122582308c40307fe184233cc5810a9a429c0e886d11fde11cc26245db82f607cc39f870f0bb519462ad85ec8c8b1ba445b417382e6253a2f6c40307fe17b231dc729090e1f320b9c5130c7605cc43288910a12132c4b0417390ca14244b084ff0c8a25940b988b68c8b459427f8965223a454c471897111fa41ac2a3862525a62032321c4dd036e0faa31dc2d1106118be3c1801a8c2b0ff42018b490cea4042308c5b921f1181e0ba884282e715742ed8173259518160a884588be315341de8f5109c23d3a265c3fd080615240a284cb21a517b62dc87af09b917962b2854d0b1d178e2ae81cf0806100442987af0bb5177e89585208bb7100c1ff817b09b9175e16c834f23d60834873420181fe0802145c28b01a112161ee823b056a12141c783370ba1174e6288b01247a30122e2cf631012205a2dcc40108061dd22d9c3dd234d16be1d88cc28b5b2d2421388050a3e1de420745ab80ea1f222cfc349216202ba2cec56508ba07f2227c60904363d54114844f04ea19ec01345938aae15645ab453b877a07a2298c3e51f35146e3278cc28a0f141c28d8a21029a2a0228dc143028e2bba283cad114ca05145fa45018c261852008c011106513c6008861089c300443c644df802218ea269c0110a35133e00887f4880b004420244078022101a1a4c0110691004e00880128227004408944c980221a92245c0110cf1117e008864488bb00443214459802218ba226c0110c090e5e0088396889300442f84431802217b21c2c0110a0d0e0e00885e486eb00442d942178022085a1aec0110b5d0c0e00885aa8207004408142838022167207fc01101fd0856008830284230044298420f80220852106c01109e1) (ReplayFast.packedGroup 6 0x44a4317404187c609c41de8793008207e407f844d217e3da2020c18b02a201023cfc59b21351e762a38c428f37144c0a24793877a49fa3c6cb4d113a2f523c2cb290cea2d4a1f9c3fb076e0db41f983d922c215bc1818f6902b2024c69293010a4e0124363901d04c91dfe1438f9516911d76061852508b2113409c45d78eba16521f8c54306da0f5c1da83f11f220fe437992cf0bae170e7cb87c10b85175e55186c115fd13263998f5e844b0ee40e982d903220f7c8e88dcb0992175a10bc6f30492085c112830289bf1acc30584df19e91dde1ec875506051916629864516b51dae564839315451d5e3128b9a8eab05640659300828b282c16881448e9f16f433bc6770fca1bea369c6d31fb51b5e9268c1680730f1436b401f803e00e2004c01f00111c2e00f8cc48e13007c3854007803e001a383c01f0f3d165600f85948bdf007c2f746fb803e1e82267c01f0e0d0dee1de8046828b2a1c2678c2b14162bcc01586fb0dee05145a6837b035e312a1bdc01f0762073491083d30e121cc439c87111ec62024403904513b6464c7b9814f0bce183c2de865d0d221fac2f7820704120dea37dca0b15e600ac5ea86fb1a2e05145a646fb95e6312c37d8a0a828b1bdc2da850902da395c0a1814517fd1c961678ab6899f133c615802b0e4a0edc37b91268e4b282c5a685d1076e1bdc89b81ab1ce205e45df8d1718411c861dd8046899f00ac2678c2a8e2f152c6434011877a004238ac33d23f50d4e08a8353100919e62378ae8805700ac0ff8bd5141619e41628c2a8cf3312433c81ff00551c2666e8b9a8cf300ac33c85ed14162bcc37dd25519b22e6a33cca0b093a312c5ea854304690e9e1e883a68057312450582d1005512fe19e8cfe8057282c01584bf0cf21bec2ac854314f212742bd87bf1ec63fd46778c0a8e07156412846fb967e28d43238fe3035e33bc59b86b70d660cf475d86531d6d1b5e1e08b368cf3282c1688a0b005612fc33c92cf0a8630e453c849d04a215ec5c687bf04e23d8c920904507ba302a33cc2d1167d12fe5058b4d05a20e4c5e4402b989219e48bf8b4d0ab2282c33c802b1522150c24e82510e3e2922015c679169a282c25f8f9306aa150c36b8c21093a00aa36bc5430d83127438f44bf8ab2282c25f8251174d12fe2a185591416094425f46a59f2e1f0233cca0b0ca22f541c98a0a8ca30b2458d42e187b61bcc8c0428d85b223420f8cf8b052a07c4170828c8c8b0e4c5f146438aae170a25fc557093a15ec3df8f63208a12fc5c1463b84a22c3a2f6c6f31f611746891854d03a21b442b18fef0dea41fc2398679231214f22cec3e3109a07f40c580fe808f15348868f4f008e0f7c2ce80a70fd916fe379911a803343ec7ba918f02b61494061844d00320e1c09c84588b730f541a883f8842f15b410b4549801e12da10bc6eb0d2a085a17ec3b904360b6417e41ad80ee06b228ec5af0a33193c396451780ba136e07081df8e66077a265c6f1035d077e00f83b10a961a5c0ef81310066439218dc3d3039e3d8c404831b0ee1130616c834b0ba112fe1aa92228803152c39887fb0aee053a195c73d101a276c900868302ea0082194c6f7226d08ce1a4927c82e7132c67a401f846625c42008961003e12fc432832b0e9a0ca200fc01f06520ec428284c10b7e007c42e90a1028a05ca201c3a32085100627e83298656130400f85bf0a8a0734201840112ca253c2aa879d0f7e15ec163849d11fa0ca441844cb890e05c2195c32b116d130626585bf003e15142018401039a43142aa85170981132e260801f0b7e15140e684db0b721f04265857a89b7136c2df451786560a0445f44dd8cd6187c68044db8aaa0a044b244cb8b7e1ba424e88308657007c2df854506551306119897082e71cd43d48172897f132c00f444b8cd62162213c3a30306157405d43ff8ab647ea0f5c3bd019207aa1fec8a724d9007e00f8233846616fa1bbc3bd228d0dce0b182828467150c2018557080243141b9841106ee167a0b9c3fd080615042604113878205aa00fc891003e05cc4b881130466260414089548467150c11989530de60cac7d888be84670a044a7411382e608cc4b58113116e4a1c41842338b7e0ffc08988bf04661f047b38115058a239c30e890487ff1a747f182c511f90d4e3bc82328657100c20081cf0ab243120aec4b30336055439241138ab2136a00fc8910226007c0ae883105a2253a0aec17312d605744188427093a1554201840106a60cac45b4353a14e148c98083fd07fe15241ec8f69221205d40c580a70bda008c0258d7508f635ba0aec15b02ba05cc1a9815d02b2109c1fe840307fe10042aa90c51a0e112c686435386a625e2195c1cf0f25007e089801f235a0cac213c1730a8625aa195c17312d6155428b864485f706340ca8348803f044c321801f0a7e146428e85431eea0bea00fc01f02a2056409d83fd08060cac26087a50f5a19140ad8173084e0d4e1a98926884f056c0a8815902760ffc3aa8175084e185436b432b82e625e445e86150c761ca449d897d0d160caa00fc96102e625ac2aa840307fe19148c784bf0f5e13740ba801f06a6229225fc3fd08061e9c25f86751235191606280bf116e113442146438c86044a225c44b0831190e2ae81730c863dd429f851712d5190e2ae81cf09b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102c24644e98d8e099a272d23300050a567fc90410529138606e80db099d12ce1b482668957172490f448995162d449718c1a89073b643298eda823715f4393811a885b0e447c2442987162862205c6190bf505be0b78c4680db01b4840416f97fa051c545406180c20692083d04721b9018600186cb1f260184282850302de041a193c1b91bbd041e2b984a5020e0c9c8978dda87373dcc57b435d8b2e42e21a0cf630f7e1f1a197c3191e66194c79e43198c9e195c79a4299a22e0a62178c21b1a863e12083c1071c3221bc85e423180da42e2030c00300c20d841fb800300c20d841da83ef070e353a10cc29b0baa0a52030c061034b40e40014187895612ca030c00300c21b2c7c94085848a0694839406189fa1414030849d02de2f4c2a181870966068c2ac857b0f7e3d8c2b38003076a15cc1f78389077e1a1c01881f301b205d4105842d08561294042420b8d6a13da0d1c36b0005061e58a81471459018624e8003050205bc2a1863b0a0a150c11a806082df000c1ec83b50d960fba006c16f1dcd000e00689ff000615cc24e876a81134bc4408404d881e3eb44154003801a27fc2b986f90a0612742b984a50d3a00b436e800305ce09f426a84fd0d7e1b1c20b8edd1db23b0c32e85e10d1a1fac7e4821904363a5a006c00d05a2000c17384d50ae613f4281804d094a4b9420b86b50d7e1b2c363857d1dba3b0c0168eb51db21f0432e85e10e66061c3f087e301121f5c98186911d9a0c642768e68830f1c8c7a689aa82e70f1c1e08b3a82df10d476b416d8c164972099c55725cd01c63e087cb0f0618ba030cb57165a051c51c4057808a202a001c4fd000501362b992e5227d000e2828503000615cc972878c8007140c0268ff7001a1b2c35f86a9005a135436e830f0b221fcc3b7907d0a8605b402b857325ca12947268e691dba3ad40db82f1030e000c1a0805d0931015e7fb86c70d5200b426a86dd061e16443f887950ace409c36884ed09ca15cc97284a50aa2344c76c8ecd0a7a1784241842900c238e2026c503001a15cc34e802d02da4b942528ee11c9a141c2a8804d0d8e1afc36580571dba3ad4734831921c5015e82a841909da3ffc293404d9a261b443948cf50686120c27440358da209c41cd400d89fa00342e286dd0ae6135434e91ab005a140c25292e51cd23b8435f86c70d963b7476c8eb50cba178418c868d0fe61fc43ac8795205608c47528ecd085a3ecc1f086ed065e112416f821f03f23a5c71280350e89003628185c5001a46ac02b81750ae6102c276804d094a4b943808ecd1bde3b0c2be84370f7e27f43d589b880af140c2b98057077a129403884ed03c63f5c1059040801b13f40064057877a3d3a006c505001900c62ac9294801b1714018850323560ef42b984ed001a12940f1820b1e9e01c48208fd6801b00c42e285030ae6102c00684e1094a041a006c13309da140c8d5857300ae14ec25280711fae3efc006848902dd015e205804d826646ac3de83e711260d740d186cb009a092413240318b8a46ac34e8569077a15cc28184a50062078c065805702e610b48208085813e041a02bc67909ed00c62e2869d0a0615a42b984a525ca1c043cd802d1cd21dac6f78ec30d7e1b1c365803100ae3b7476c8eb5088602123cdd077085a01a429684f689130d3c3cd435d89120d723cdc3e10d520ef40e890fb216a439c13981a5033a008a2e2c79b141e1f343cd87d10fb213f42a184d50a0a0f1c2ab87b90f123f9c3df87c10bce3d9c1d287d5082240bc3e785c502d60c3c30785bd0cba0cdc34892230fd620842f747d989fa1f443e6879b0a861f923eac3a5078e155c3dc816b0fb21f2c3c187d48fcb0e941e38557077a14143dc8789082205ac3e586830c3e0cdc3c187d50fb21d240d18db3066201cc1c782df03f20a6a3ecc9f70fbe27923eac601067226523e6c79b141e150c3e687d18f3627fa3e6c7b90f823d9c81787cd24d91f3e4de8b4913651f3630f866b08b50dce0aa83728f5f0e3c66844ef878e00ea20bc41709dd1ade35f86cb060d16b635686b7060d0be600282f88a4f384c2d888c11e35082e061820a84030f8c1004147828e16b2105c0cb041502be29380ae810b06e40424687877a419a0cbc197005102361b1821b011a46d224fc39f093d07e606181f88b2b1a1c2ca44b3877a1494259853b1e9e032c0b747a18f421f023d6c06f24911e9640489db1ec615fc450926d255219742de87dd000d1e867b3879d98522d245f6479b8ae612743c6c6f90ed749a47704725813e3ffc03481fa8e27125c7f846798a4a3d3a332c2950532172488a4651893a092a322c33b11d505760ae90fb0862122614181a10416122433c463b8ab21c4c44e43f5863204fa1f8c017001605ba0fcc0cb004505163328137096d04661a790d8822f0f748be410d8f3604345058117059e2e92086c1f91416051408b811907e20f5c1b483f90e4a45fc967863b021a0b3c5d343f19416045c0ff811985920b3c5b5411783f205145058117059208145f0411783f2051450583f10f1a07e40a28a0b062a0ed43b58651021a0fd4322410d8ab2150c1e981190716045c08692be8f1b31240a281f90eaa177c10281451416079c3ce849d0ca215642bd87bf1ec61e32317c3a52252337a0fcca0b05a230aa07fc7c10f96) (ReplayFast.packedGroup 6 0x4cc2ab83c702e62a842158adb1fea0cf421281790e7e0dc41cf83a11fa21d9c56982710caa0c7c7c283651d6a08bc091915a885704cc0e4c6a3039105ce02683a30a8a043c099842b02e6006c3dc41738266043c026842b078e151445686dd0f7205cc274442b8ae61b7437c83c70a8a22b4351842b0b323bb42ea84928857151436e842b0f7101360878ae3026612a42ab804d09db13f461444a9a35630ba234cc8717d9006e3e087cb0e661e0c00d833d16fe15dc208446584e23ee40f286331f0a47ec223c33d17d110ae21583c7115a1f043e585210f0613b4593442b87ba09c45718b3d248242243988245190e13c410a8bec87430e841d18ab28843485c206c2cd16fd08e66178c1b08262ff20d1cf670229043e08782811516155c0d180031336094452241a3821e15440878133005e28cc2a182811516155c38f92f91489043e09981ff021e0a042328003141e2d443818b9e821f11940018557021e2c2c12889ba821f11940d18543093a0f4c0e78557000613542b98fe5092200c4087857b0c6618dc31a80d9084210ac3e087c5196e1e6423492e325461dd40bb865f0d221fac254825111be2e4c2f7840d088d068e2a183d3047212540d192e4847308e4296446582660a042328b5110760a0457b85430ab215e42ac87bf0f823d8c3998ff50c7e306c2c28bfc88cb04cc41d813301ee119443386050a061862302cb331542150c2ab83d70af602743df87c10c663d8c7b38fb91efe1a4a232c13307ae03dc2a186a9092e13dc7b3805b0c663ee42328b931efe1812354c6a90a86155c2bd871f0f7e1f047b18f671fea1a4c7bf8ada8d53150c2ab835524461efc2bc469d9f560452349cb0b1fea2dfa346c9ab190e27aa343cbe90c7e2b6a33ccaa1190e2c9a2c8c591156519de8d5813282cb0f74811415782ca055c309c0e901de008a0f8c3dd03a20ef413880c903e23ee210cc3bd04e203247c582190c4e184c9254507a35646fa274c7cb0f061f04276801b067a2c8220ec34f080905ce2ac82710f7e1f043e58f630e663d9c3c18ff50cee05cc2bf803b09d22b3c20e8387074a1b6428392a88cef09c46078ad9248219c61be8f968a430f743df87c10f963d8c7e187330f0619c41e2857f007605d4274852115ad19c63998aeb190e3e5c1dc8bf08cd309c440e446581ee119231dc179079608d220ecf6324823fd4570412b825604b401f80d482df073439b91c0826719a4099863b02de19a44ee8003083a2d9a334c54302de04cc05682810592283a2c8cc8716e905be2a1813302de164431dc28117b11646099816f14ae1ba458b863b25c616445dd463b87a612840d145918dd22c5c2ac859125f206145b3416f8a86159c09986e902de0a045a8416f82660a042b386e9238a12240ba83d506aa1a8c873816e8acf150c0564535975e321c5624483811604b2087c5570af61efc7b1856723863f949008535021d04ce09984830a0618be16385908c33125c5a24121836e0482302c49715d915462818550884f0f2c2134233801e08ca227c1590c090c661b2844e85ef0cfc17b42ff8cb20c6217cc2ff05f117ee1dc87ae8bc30ee48b34173878a05ca2eec00302190b861d982e08bab0f7433444d387ba134a2e2c3a3112902ee1e280ba880b0ee420245bb892e31022c8c497179915a61e183c11775154624b8a7e8a5b000c4e640618a86018227dc545074605aa27bc5592015120e0998503072b125c612423582861a4a0d1cce71fce03640d14133872a1354241823509ee150c27d8b1717b2150c099872d0bce15642bd87bf1ec63fd43e08f6709aa13f447d8bd324da40bc30786710cba1c2c8ee45078cd60cdc64244fb94be28b41e385570e5a4a5c2bd87bf0f821f2c7b18f670f0607cc02e87a489ef08d45e244ed8772118c00d4235858e08d2274c3a31e9a06dc66f4235846a13f495c4235846a30bc241c48309d215641e284ed0a8615ec3df87cb1ec61e0c0f9817514ae1e4401d8bbb0a6e2eba276c2c7090513a6241839509cb0b1c58b4483978a150c1ca8483167a0f3c2ac857b0f7e1f047b18f6703e605d429b84fd0f39120e2a184830ab215ec3df8f63099329dc7fa8c0689070e5459e446589423faa1cac39509061194246c2d113b905be27e816e89070e5407a874908ca150c9438a5717b22eec2ab85bb0c0111961638395978a0e54943854308c90e561ca89fe88cb08d46174463866e0622178c65d0ced0a6614c90d705e1102e0f28f8482c70eec0b181e2872b000c057c2d1015d0a5650782318c722772057c2c9059e2d8a04fcf69071202bc3c34061874a05aa021c26104ce010c04f4003800640cc03041a5800242641ca41899ece06220d1c6331fd506268a784c8815b18e42ee407381120a1a030c1a500060ed40c484e500060ed40d18061015a01cc36f82311f8102b627280610346000c2058069052a118c215856701590a56001806109ca01a41da829504b6068c2b38573094a02b49728573094a121c241440b834613a2056c3b50dbe01b40564061881601847d9909308ca118c2464465a1263ecc2b991fe80c3102c23281a308c6000c1da83ef07b60efc0308feb0c6613ec50792b31fcd11960308573094a4b9471c84651d49102e28185670346000c1da8573094a4b941f78d1307b613a49578fd70a5a)) (q (ReplayFast.packedGroup 6 0x194002801b028e0c2c2a184130f821f2c7b387830f3a00d42b88067058e016a185c1ef04321f043e58f670f060c2c01ac0350187150c93640358736187c01a82d110e900d62b881d1077a00d47c582df01850e6e1cd82c7175d0e6e01d83c309190c2e10c87c11ece00442064147821a2fe40f781471885027604e82d900ca0eec002801b0d3e14dc27a834f00ee06a482485a523d619ec22442198a86104a04ec54300360014032839b0c9a104c3e08f67022a02745938b3d16160b1c1858219162d027620987bf1ec60014677809c873719346158b4d17f2150c1d283c50ab20cfc0b54397985604845a64065800a1b4400d854301960e5c20987bf0f823d8c7b3839b15c64b2c55081d300ca04541638ab31efa2b12032c54308261f047b388a10cd649b430f87bf1ec64b2c55087cb0f061ccc56982f700762bc41e190830d3e14d467a90c106ea0454559806506b21b9a1cdc54300360014065839708260e6c3e08f67063e10343e08f671efe1196163869f084317545b3440d822a2e221cdc54300360014065839708261f043998c8717da0b1c6778534813b4b2c04e8bc4872f150c6158af302422d341cd8bf903860b345cd41c3869e0b640e9840d038609d46e2867b072d0e6e61588ad078633bc5ea40cba372001600d80051896032c6178555074a4b343df87c10f963d8c7b387832596045482182c716a22e7c60d918b17b1032e00d80051896108460d854309120c6c2a184130f823d9c08a8b9f0e6605f457b839b0d2e0e2c0a780cb0cd604ec058861f1a022ff2210c01b000a312c2a184130f821ccc7b385b915ee0e6c34b8c870cd604ec3018bfc86171024108c2d11375016e5e981b1175d00162a1805b0036084420987bf0f8220247b387e9000a119418584130f7e20243e08f67050e074c08a846917122f1410a842088cb006c02d821108261efc40487e908ca0a1c0ff8bba88cb16e4002c01b00b6084420987bf10121fa43e08f6708ca0014185c469180d00167b3873303a60a1c08a846915c610745e28b8905b23df41dc80050615119600d805b0422104c3df88090fd21f047b3873308ca2b6c1c58f7f029e0a1c0588b7f0c3e3e945dd44658036016c10884130f823d9c3df880903a60a1c08a835508ca0ecc1468ab3042a2b12232cf67022a1ccc2c88f930a69084608686e9185600940ff8bd480b7150c02d8211021e104c3e08f6708ca2cf4234c3c70b3e49b2232c10f08261efc4048287162e1f047b3811516160ef43f49169166508462ab801b169a0f4c1088c2b074a009416684bf17aa1b5c5cd42118036016c5a685b925c6305a02dc54300b6084408784130f7e1f0440487331ece1fa433c8f7f16660c7c585405b8a86006c5798b4d0242016c61544478aae1cc4399873910121f0440384cd2325016e1d8805b082218e43ab922117a90c163f4817d060910ae407870f1f011086008879c816f27d405b8b7e883b11a4571421195ee043c55042018ab218ea0f7c6110a5e039c10885e303de0dfc062834908ba12ba065c33b0d5d030e06580c308ba0802209c5550af102be0578c9c82d30ef40648168835b0f9c0e986d104e2360c0798f7d02e206b4159440d83a6070c1a7821b1a85080e35d820287fb03dc11d91b082d30d0c394863102d2078a185cf670e660c2a1d0c3b524ad0e665c382bf17850e46064834b04363e141c8827308be022c120915a86e33d9c6d588a080230f7c008431f87720a361a7828c86370f6441343058d1645aa13fc01b021905ce31984ea821f0f4c423409d879e211a00dc67700362a2c00d817314de043c53b83a50a86155c13f851b013909fe00d8550833b10041d28dc3063609fc0a74173821e006c53b842b02670b444cd4085842a0e6420e401b826646ac00d402f93ea0d4c5bf401b82e6006c0ce802f00060e942a180850aae0c7a0e4c2d1141106761e383c1183502160b5833d06e1006e08785730df200bc00185990266006c04281731dda124c19f9224805f04cc8d58173026600bc1d081c9033a0e94182855707fa0cf420643fd87d61dec3be8f631ece04543494305833a2d4460d82f98ab212fa115c33f088d06761e383c516a1021635183dd03a20eec1a784d305b212c408c80850d1e009c0ce838523d608ac011830504ee0be21d0c133005e04cc00d817304e203241de829b0c3e086411c854319660ff419e8f8517d10dc64fa82cb16fd0c7e5078353173d08e61e083c5166506861e284be82e7043c0b98003171227fc09982512356155c6174173821e04cc0b98133021e006c2ac81a109923d8c3df840f09d906862a182191712066e08a8f6709ed05ce0178b3c809b150c9718c068037013400d81731356000c1658ab282e7006c0268133024207fc00189bb05962c2a00dc133009a05cc1f180f30e92477c0ba819b0342006c56d833d04720e84559842103461df211ccadb04e20794159822f1f0a104c569401b826605cc026810f003608e48d582cd173d08e61f180f323be06840cd81750e9209c40f282b3045e3e148d58238803701341d1854502e604cc1f180f323be06840cd87490aae0f1c45684650aae0e8c2a2801b0af6155c1d182cd0caa1c545bf4173809a04cc0b9831f23562bda18fc12123562d42090c3a30a8a15641e2857902d604849514173809a) (ReplayFast.packedGroup 6 0x89c2e04449804a103e0098a8a85f30c2c17c840f01db3dd48c780c5017e03b2207c30b05f21bfc0c9838706fa0afc0128abb174e0d9c179855511a22e8c3e0840e85f3004c01282f8885b136476b44298d161fa420ec7b119310c2e185841d084f0b444f5441d86ce10342ee83b900320b4416389a503121f0410d882d0d4e277a209c66b0be90c8e3a68322881b0fa4057440ba2c22eaa1cdc69909590e5e0c487c086e7284c3f489f686af1afc30d918e86471554086430b87d2004c03b42f9859a2932030c5550782018216dc55f03061a2c81a42af85760ad20c6c3e10d3e0d6c0c6922e853b18c43164139832a06340f240ed889a149429181fd03f60e1c0768615091604e2047c08f089909ce406873d102d090e1d3880c819f033c01342398262052c00f422b8abe48aa10ccc9504e605c2073c0e7012e05c40e54201812e0802046c3630119083e1de87930192078c0d681510c250826092816301e303c4011408d811a054c2f042078dfe210c1c4818b031e11340f280ea84070b5419c92728403210c07a818b031e079409240ef86ce025c07741e9907a03cc0c5818f03ca06b2074c23b055e17ac1ab80e8837f0f8492c40ef863232ea074c0ef01d221ec011408d84e202320d6c097024905c60a9815f00450236046840a82d31cec671416384e603aa0aac20704121dc20a3c3b1075e285a099c63900b1046e16382c31481044e078848281af1a7c22440cf87ba08ec1ac820d249d02de92892a8815719d4320409d877632fc0aa834903d1021e7fe917280ff0ce4213407d859a0b444c8407780ee294c168899280ef0b1c22a402f9512245c01740658dea158c7f786d103a215342e8907f08e6138a01cc3ab048500be5448a77005e04cc2998038801304c4004403980724a1c5194039809a0e948a98a230a9600e436d861f006a454c5118a6f07ca158c37891af0dd62a1c3418ce3084e0c8c39e83372592299a01cc8070f060b1c4028711074a0b34954833700ca294451d8039093e28642148a4f03ba02c410d813b085901963fd8f6300ca28fc67186f1235e2922032d153074a201c3c192a9100a1c443fd8f6300ca077409d83e5066e158c37891af010e1bac31e820f1b5e01dc91e83390a1229c203bca6119c629a2032ca1d19c61bc48d78a24805f29dc0998a77005e2a248a9804d859a291201cca5d22a628ea017ca8b005e00e40998a76807329dc54482cd148a013401c8a32809b0b1c9268a56805f00bc5448a77026600e688e8035858e295a017ca8914ee2a2c5118a6f1466152c0ce83b1215229146e18a8724da40bc30f866b005e116c533402fa47a13e4542402b822a2d9a009c573003600e4015803500ca032c017854308261f043e58f670f0618042068005006a01942b9801b007200ac0658013005e05f4026854308261f047b387c30e5e1f2c3c1860113fe01f41b283bb043601fc0b88cf90c620b6c011909f00ee224c132407f93fe127406c837304360d942a184130f823d9c3d385f50cd619fc8038c290c3e46f414e80b1023501f61b281bf00fe01f4612860d19761032026c573003600e4015803500ca032c017817d03560134738833d0d96398a017c555180e150c96687c11ece49b4450861f0cd60d9437e802e802700e40658573003600ac0328035000a150c20987bf0f821f2c7b187331ece1e0c0a38729068633e43188013019e02742aa860113fe2b8c8e5814f1ee613745c4409d8a86301c56d926d11420e2c30f866b1a0202da01cc065006a001400d80cb013a00e41dd86d107ce15c40b4834322121ca467c86310daa19f422f80ab01ae16b467a40398072155402682390226018619e806082272ccc2a188468073305c6158b4d00720e9417c409d8226150c065809d08261f2c3c187c11ece1ccc032860115c60e2c0a780b10c3e12f4206409d806a032c089854308261efc7b187cb0f06051c3e08f670e6615540328c0715b649b44508f4d0cd604ec04e83370612086c7bf8b7e813b019401a80050036027427d4147809a070c2bf86011665044e065800500362bcc9438396819701941708004813b15a42bb81ad16fd019600d809d021a155401a811300ca2fa45f68543074a032a032c10d028e05f419d8065093e1e043bc821880cb04342a1806513fe104c3e1872f00fe14346124147980e0b444fa411380ce00142f6801b013a043401a80050356070c0b186f302260cec1018e7682272ccc4fa8543238e45fc5dd406780ce027401a8005003615cc015854308261f043e587330f061a34089841d0e5204141cd41138a86104c3e087330aaa044c56991cb24aa1642089c54308261f0c39785ff15b605f4322833b00fe2bc42868aec819708ac089409d813a4a1c002409d806a006c0d580050196058c0e1809d009a08e41158146838705f40bd8b3282c72fa43da8b26828f15541cf854302d501360268b3c8197305c5a68bf9075605e419d8559017630ac04ec6f31ce1019e01a801b0a86019c20987c10e6619e4971868680cf305c5798b4d04022fe2032cc2b17da06c4614403580360014032809d006a019c086854308261f047b380cb038649b431284648197019404e80350a86006c065800500ce043420987c11ece070c20640678686184439481990692058c30a405b893a277201ac0cb013a))) (q (q (ReplayFast.packedGroup 6 0xb040a382e705de0f5c1b080131516089c16c8fcb0f7e20b40c44147802628ca061c2fb00260b8400d8a33081e0ecc0a382071492285c85480c3147d07662a183b103b1057e009801b044e057a1c6c54514450c1e3798306847f08fc3048266871319ec29c43858d1e0e12193c1b7064d0dc651f87e914990d7e1c48a7c86af3a1c78b81b71cb90cae1d6854503b90c2e24e899a860f0ecc8c142fb85ce07fc177c06305de004c1708543015a2a2a177c06300260b1c53b42498c1a09a2113ca6f21522a2a0c4c013150905ce35f8c9280e7018c0248173044e2d34177815f1f1e0f6c0c485430ab209240398c4a85df018c11382c317350b06113815e85171a742bc4249815a2bda0ecc44703b9062e1a989a083131edc2ee4173844e018c1638c2a82bf004c54341338a86471c4ff40e78c4a0ebc09940678a8a0f3c2ac92a319ce15e402e80e10f823d9c7bf81de80c700845d7402b8fd21a2c0c1841c80430be40248063049200ac1d983670a862f642ab80210f6e2b140c4900a80432c5c5ec854300560ecc2ee802100ce030e146832a80cf42a40af89d68043177485483d30ae64a8c6738fe70d3605d406c86330d06008455f8f7507f613aa015cb170ab200ac033828b0186143c0738b6880cf1564015806701860f4c1d8854302e6111c34b813b031614547b18b650f7e1c4a0b9c5590056019c06180e787a60ec42ac85431efe111c3fd86971ec604ec0c540c396de231c28a8bd080cf156404480672326030c02d91c90529030e2ac808900ce464c4ed85e707a60ec40ec8543119a270c24e84470c6a15ec01892f507161a5c07386230066050406184e10b2900ae2a182c11eea2f641e9802b092a339c7f380d902e50b065548acd0c4a0ebc208428b80b600ae2ac85430af61f047b3802a84930b840314225893a024a061cb6119b2275a031c2f900c62f1406182250491099632a865900b10926132850f0491099613282258f6e0894562426586ce1774132882d05b20dc43e040c38516012417c8063178a2c7c2ab836705821edc0618a9685830b444d8428b80920be458b8bc505160b045dd428b878a15642a1828b0a6d0b061e285430a0a4a945ea42658bba0f142a1882d044a4a8c3e081831ece2afc450815b0825092616889de81870ee41cb92cc80c70be428782f90092018c06140d582b6463c17d874a81872f142a182490a0a099441687c11ece0354061428b82ea171c0f94063962e2f141e285430a0a09940318287a54e14da132c2cd16d509261668b68847315141e285590f7e1f047b187330afe07d47a682392579018e951818300c508961dc83c50ab2150c2bc84fb08c61f02004c05d001207720c5c35f03e605d43a5413f8a8a150456340a9a42202a414540e78f821efc1b083b307aa0b641468fcb1599035608a864f0cb21cb45b7406380c62eda049c183027d019e4f1825116dd018e1668b608093039c03180d50126018c073818b175a27546318bb10aaa01241da8225157a15140338bb5093a15ec3df88090fd2102a112c06301ce024c0c58bad0eee012607380630126062c4ea8b5f0092336455e404980c6039c049818b00922eb20c5c3571789057e2a18555093a15ec3df880917b21fa45dd40d58dd22f12049c063175e018c22482e100c6039c5e2406380c61ba406a408f876a019e379915080c7019c03180e7011e0c545f64063811e062a024c599092615bc1ec919906da15cc7b885df02b2024c98085150092012c25292e50d8e1afc35a82651e463c5472d8f331e7e3bac7d985b100c5035604780e717d9019e04780e702be019c009925514c5019e04780e702be089406a8067044b17b44f382c116e1081e312841082bf023c0af418b85920b0c4e24153a5b23dcc55540d5932a28f466c8a1a811f0354047878f04920f9c93b830281ab023c17080d4824f0d4c55640d581ce117a047c0e70616049c3748c2f0a0a47541b380ed03a615cc28780f50ade1bfc4218207070e0df41c6818b02a61254047921101aa11bc2479063096e35ea0a9d2b9227a0a1a093c30b06ae0c2c0738127140a127418383670a8a33645c8800323aa15ec7bd87c0824f10c4001810d044a0c1c09389f3050e1a2c407870f101a3d9c001810d07720d9c2878f73140219ac64c8d8702ea0bbc0a94431860e049c4e487ef050d0c1e183835787b2465c2ef86bf200900661ec919706be3dd400c852306ae45b2183c45915d626a45578003044a2b9c56c87e910221de42a1864315d5054e18381530861116600c80ae889b1efc40487e9180d0c2e073844d01ce0c2c22c845f802629da22cc3610026116422dc3d907f11166164898c88ab04544d1430b8616039c226c0050dd229da1c4c7e914d90d2608a8a408617001420785450836266a0c7c6fb0e0e1dcc3b090c4824f151420d40e7858e039c5d740eb81ea15bc37f884306fa062c0c783490466027c22c408f8dfe0e24421812701d6023a0afc00514cd039e0af830b044e0be407680e70a1e4a1c2268ac9157e2b1c566868b0fd2203c3878607193111361b383e90ae61be437f8207070e0df42cc8eed0eae23443584449800a295a17cc01314ad089e282801a81cf47441a681910c22039a0afc30b250e0be4185815f0891081e1dc86ff040e0e1c96a415f87721bfc103838702be) (ReplayFast.packedGroup 6 0x85a0d1c0d502de06440c982510b7e28020c9c19101aa0b3416889ce832306443a6816e832307fc02480d5044604320b7c193048605bc63181ff0322068c2ab82d123962e2a0d1c347186906460ff816f18c6064c06a89df139e0afc500416f8486064c06a82fb03fe01240d1816f032204341ec856f03fa05d48b0826d17020b543f4903722522032136c557239506466278ba30aaa472a0b7c0490752151461a8bc7171647541e8826d23a605bc39882d305aa202460486e103220f7c1ad9110834707fc0248243039a064c06a89df1416068c4e742fb8326035408682fb060e0b2c1628b68868f2e8c15f8bde860f0bec0c980d513be0afc4e742fb8326001c17d830705962ddc1438d7117010c1e1658ba285f7064c06a8007142627b41438d7113ed090e5788193832607fc91e80488327064c0ff854101aa090c6318ac11352106c575424383fe01243ef8aff044716dc416419383fe0fa406a8aaf058e269206ad2872516090c0ff82230dd2064c02480d517422f6c15f8c3081ab073417d80d518690bee6238c15050f1fa47a9849e848707fc024822315f64a2c56e824303262be2121c7e910261e0c24f8286844707fc024822324361ccc3be87c1048620b40248541060e0bec7b885530af10c1e8eb8049093e1ee41cc42fb893e2efc15f8b8284471ba40ff81932516088c579428b8aae092a06ac1ff25162f1c60480d521590a1e3748ae484871ba412181931855090e617928b108605d42148c068447210c0ba8af708522ab456282bf15c5068e8b08a1313ee090c1b94127a3ae043206acb8b074e3022068c555118d02fe07b8124807f463c90592c31eea148c0ad83bb06ce0f9405f914d007e034413b82231a360dd48d186b50ddd01563df87c110123d9c08a8370800f150c02a82e7000e0a1c039405580aa0b9c00380491615015606181a31b9e0154145812705ce001c01083cf00e64a8c0ba81830a6e0afc60340558516049c17380c30346056c1dd800700420f3c039855509aa471c951857903061f047b382bf05f61d0c06a805485f727cc225889e85170a2c09382e7000e00841e78073254605d429b830685170d34093c2e70186068c0038021111a0ac416181268347150c0d142878aaa0a2a0d1c2e7000e01cc2aa85790f82068c173800700420f3c17d828705f60d1c1a6c2e7000e008403985550af21efc40482c719462e421a3c2d905ce030c1b3800700e60ecc179836107aa0ecc16c87bf0f823f2c1468aba85f7049c1738007004201cc17d8307879e4a8c0c182c716f90bee8d980c2824f0b9c003807300420f3c95280ad170d00267b181cf03ea055400440078186143c0ff8007024e08fe1668b0a824f030c0ff8007024d08e62ab8b50844f1414587419ba54e072a02acc2b00aa303c062c3cb25490156854844d105a3022003c0c3000e01540cd80bf059a2e6c5bf80c31eea14fc2ac8146817f056c1dd81d105b20f741c2885880ab030c003815b0776074411c918f1eea141405f80c50a5208fc1f28367012e0154363822704ce08f4350423f8472001c061918f018a14140ad918d0ae61be402ac3671d7e395c0d982e7012e088c28a8347039637dc11f841f1f7a1db47658ed70e32015211cc0c3000e373c11c888d0a0a043417d85590af21efc7b18ce3180d0bee1f286d106ce056c1dd81d105b2134c42c91eb071108e6003819b021a08e40618dcf0ab2435434e826f905a15ec24e8a008473043486a8b91215213045be419b8a0a030a06ac34d01a9049e8c68b3c800f049c00381ff1615001e09380071565062e3058ce0800f001c2a182a105ce030c0d9818b032f0f141d88559039e15e424c92a30f821ccc2c582390011062e09380c3231a2e22093c02903fe030c8c682cd167900a62a1819a800f0bec0c585590a8615e43df8f6301860424003812715760f4c34d92010d0605d40148aad030605fe282810c824f15642bc87bf1ec604248d5810d19c633bc093400785f6062c2ac85430af21f043df80c302120d9c1688397000e04340bf82d90b0a0f747e58b9082ff15642bc87bf1ec6338c3e08f67170e12742d78f73076216f40524007872e062c16882fb0a86030c1b382a109aa065c18383b30ab215e43e08f670e661efc7b180c303663dcc0a783b1071623442de80b501660b4c0bf8b8717020f4c34d8fe7046e480433680dd000d05fe2ac85790f821efc0e783cb2546339c2c5877102fe1384137439783160b4417d85590a8615e43df8f63021246ac0868ce322fe33bc5be43078ae61be45c88b7d1d7e12741fa8fe485f71c0c0c5c1090315065e3518196831707fc17d818b15290bee2a1839719b20ec41d981ff161a226c24e857d0f821ccc7b3828d07161a5c17d86db160e02cc25d85bd0cda18841838b13079a3f9c31b85d723b10e5e0ff83972396155408682cb0a0d0e5e0ff82d116110e3e900801f046d0d863a9882d15690bee7b992d9152902ee0c180ba844f0e3c1c086b68187030c17382ef010a030c17382ef040e458c00982fb02be28ca103c0c305ce0bbc04280c30bba155400982fb0616150c2bd87bf1ec628cc6718a6e828f171c67140a5839e15e43df8f630f820f4c7f3869b046e48042c5860f0bce1a1426b8707218a02943b040c38186004c0268a7681870b840618c6b05f6)) (q (ReplayFast.packedGroup 6 0x540fc40998f260c0c1c383bd03c61d747a740738ade05640a8844f0506027a035c36b1cc5019e03581a880bb45548fc404d894e02aa01ec5550af21f2c3c185ff021e13bc54e4035806a45e4019c0250582004c0128a8b006a00f441d80350066004c0128109144602b49108a44807b004c0128a8b004a004c0198a57006a00f451185b902bd00f601980250026052c08488610c7246540738fd1101a060426d828a806b004c0128a77004a030c0098a67004a004c01a8033007a15641cf82c1017633bc5374035804a004c01a403d804a004c5458025002629dc0d18033804a004c51986e9004a004c51981ff00660094009811b14ad00ce019929300b900ce01280131466009406180130066299c012801314ee00f40098025009900f630e80250026288c01e863300cd00ce0098025006600940098a77004a058c0098a230582004c012855500e6125c91e8a7f0a1a0622039c01314ae15ec1e1823e80cf17f4545405d804a031400d837707e203d43ff8842806703140248a2e804b025c004801f076a01740128033092a0db41f783bf03ea04b202ec0970066156401285450012007c2bd87c10e660ed41b683ef077e00c406c819b0bb20492019c009003e14541da85bf23363e44012850f00e6007c00483b50b7e466c7c8850f0c3200945a8801f076a0db41f783bf1f2215142ba87bf0f8220247b386e30c72064a004c01f006600240b880250a8a458c07b805d0132128409480b107620e2c2238c2e80bb007c019916304e200240b88559004a15141ca857b185e1f04338820880670424012817100122f144a58066801305c40048515003e458c1508559004a15140d98109032e15ec0d185ba801305c400485150c5d00261e28025074615642a281cd0366042494b857b0f7e1f043e58f630e663d9c3c1857f257a3d34804805d026200cc0508197054a08ac7b9800902aa1dc433684cf06260b5a0cbc3c50a8a08fc0cb417182e2007c1008b3c82e3145400f824322c6080411c801f0486080430c850f004a03dc8b185450af61f040f48171078e124431986711f71090e00f8201167a007c10084e480e715542ab859300e648f459641e98f961e0c012801f03d248f424f80e9166903c600e80f083eb03640fa423f87521f0467587ca83eb15642a281f500621cf424a87331ab604ba104c5570a8a0d120b8cf9d165903c61b181710bc100ae2878416804b009400f83b50056025c06481e30eaa0306092815101670304078402b803e009496f8adb003e009401583b51f2216fc0598aa115ee0eac104850515e5082631c82d5039e0f2416d82ad0dc902ce1048ac480570824031801f004a4b7c2df802b0ace2b82015c2090166009400f83b506da16fc1f7838715ee2b4c03982f300562bc2104c01f040a009600f8209004a2b8a115c543078a15640e7839f252e15ec15287c10f961c147b38783205e0ba466f4025804a08ac1638ac4845708ac0d18af6804b08fc01292871541009600f8201152e0094553423f803e07a455041a3874a150c2ac81a30a32330a059c01f01662a82104c79301920ef40f18151012e082400f422ba2c6007a00cc0ed0031089e2ad830483b30c2c017416f8946172a0b1c0130719054e1db9028829b156411540cb8366032a0a5c543005d05060318bb281bb09f400f40c585ce0bba039c2e700e500861738020800b06cc00240c18182058a009c1b3002502d62a2851c816707a4024401f8a1e03145cc80c5003e08fc1b683b7205205bc059877f16cd02ce062801f047e22345cf401f818a053400f923d018a053400f85590496125c28a8ab0803f15640038aab06820ec446981cf0a8208fc00f89c507261274031857b25ea1f0431087331ece0e2c0ee8153016a02cc0a084bb218a03748bf8b7a81bb08dc23580dd0e11007e00388d3047e042400f85bf16f5007e2ac808906820ec42a081d91946111c11b92010282052c00f838a829b0314057823f029a001c582888d1626155c5a487fb1012328c41d8b02829b03140578007160a2a540a68461044d034631980d0818b141406240d181ee4492062c23f01a2150c12180c5076e22341b68c4b2052039c5ea40c58a8608fc446823f0b7208fc1db836d205203145dd80e71835034601480af000e14540688307022a20043d488c70a3e15545518b530f0a130a183c423153d034659480d116490bee25286c485a715542ac8b3e85170f4c673423f800e08fc5f6826d8a0a30ac111850f185108fe00382cd16ea08fc2ac850f0e1a2e6211fc0af047d05ae2ab816a848702bc003824284cb088c4de4243969a2c9c1118b4a842f1a0c31983370b65068e2a1826482d70f1c0b5419396322d24031419196922b720bfd1930c66121205cc09723c102b62ac85450af202b43df8f6324021f043998545075a0cac96b80b902623d8c0e783d302aa0e3a0b7c00716e902ee19c80ba81d719542fe40d584a22aea057c50f01aa05bc07585ed03fe02ba0b7c1ff01d603542b983f302fe05bc0ff8bd3058a30a20bfc16f01d628220b7c0eb02de07fc0bf8191093a0a2c0244191a2c201245a487fb10121fa44fa416f82de06446318c2e832303ac086855503fe283c328804882df03ac0ff83e9258a274a075c0eb01ab05bc06a832302de06440ff819307ce068c5c58d7f06da) (ReplayFast.packedGroup 6 0x1242ab8099002215142bc80ff0a8a155c2bc87c10e6618fc7b38003075600844cc80ad08223dcc2ee8673014a07fc0314011809200442a1804c8023012404c80830006155c1d580410972150c50f84110af21f047b386d90ce619bc01e810d0022475c54e40498126026403e809f0bba0b44024409f801217fc1688a7c80fb00244cf8a0500fa17fc09340998a1e0102049c003001226bc1688aea8113266424f8996807b000c01081ff0079020e0018543009a26a203ec009133e04844e04077801215542ff899f23962932038c3b50d4a1d4a026c3c7073e01340104055800600244d782cb15750126001800915d628145c891cb004200240ff91be8083000c01080c5255a04342aa85790f7e1f044048f6700821fa4098801f00920f1c7f38633249608fc0c840498042000c95680c5021a15542bc87c1008204c400f87bf10121fa47b3804900360ed47cb81908093031408682231851010611180dc806300cc160401b8042044400f40038012001400140118aae15e43df88091ec6073c1e982372402464c4ed815501b605dc2f3860f031d000e00881090042012402080490062006c2ab800300220424004849d0a8609442bd87c100aa3d9c0868b4909fa291a024c031002204242ee801b000612742ab814b0af61efc40487e914dd00c600d800300220424010814b03b200c43968633249601f2018c0030296006c2ab8011021207642bd87c11ece01c41a483550092000c00d8011004200c40ff8a328063052c2ab810903b215ec3df8809018a00842b983d30062464c04180d90c660914123850d05f501c601082710006052c00d8557002204240ec857b0f7e0f7422f83552482116c51940498006004408480c30262299a020c1ff014100a60ff80208037002454580038022000c1688021003e010400d8b3c800700442a18029034600cc01490a9003e0084001849d0e3e301a001c02900660f4c2aa8021003e09c408480030ae60f7424e857b006212443df80d90c660af412282470a2a0bea014c2d100420024617801b840a007a008c0350092004400d8a0a80230124010807100920044014899080230124010801100e307fc4c740118092004401083d70012267c85490890476265a008c049133200442ee8150802301244cc815100922664038899d0012267c04c8287132e01dc008898e80ef00244cf8099050e265c926802080e300244cf8099050e265c1e3839f00421504026c16b0f12085c7f340498042007c02089bb006601dc01081d1003e010410280490346279c4db8215215227ca024c021003e010402480770a1e00cc1328033050e007c0108223249a27da024c0330a1e03d2019c01f004a1772010c009000a00cc17c802101261ba401980890aae01c404f804d0bba143c024404d815e28ec8e58a18809301c4019813f0112024c04f85570042012424e857b0f7e20243f4804d22c22ef491e8abe809b00cc01080491432013452c409f80421ba401980e11325024e049803305a22f12049c0710112155c0198021009200d44d289d901d602d2038c033004204a452b40338012001404f803300421ba4038801f00420c54019c09f01260024019899a81270094049409f861a022600480050112040c04f82d1001200cc03b41038042038618a801e81bb0024623409f801230ba044c0091515008601a802080c728c42ff8b2280b717742aa89a1137a20b411180890f8226cc3f483b9051a26d2010c00900b600845a8830d162d016e4dd802180b600841c980210ace01da02dc559018a027c1c9806300b6150c1d5810d0af61f047b386d90db619cc052800917b1027e4ee855900ee150c0628a0b001201c406e809313d60a54417822319463f44504880d051606040f380e103be26aa049c2c713fd01de0048a0e80e3004c4cd40098012030c03886d1000e0f946c181af1fc6191c1b386ad1b0e040a004c03500ee002421340778012027c03b8b2300e2004c531861d003d01de01a8009013e150c2ac807113ce1274381857b16e21efc2ee8f6319c633bc5f340718012018c1638035013e00240248b3d0012018c04f81328013004c00481ff00e1002603892870012027c03b400980e2002404940cb878208fa004c01f0c3a027c00482d1058e2772049c09f04d901c601a8157012601c467780cb02360b444c7411b8aaa0e7c05d82d1132d032e049821100e233bc04982d10aaa0e7c05d82230a1e27da038c09300e20b44163899280e308441688223019601c43a940cb8196143c4d64093813e024c01a85dd003e29044cc87031461024e01a809f023633bc049410382063ee2049cb3d0a8627fc24e8093180d046e04f8543023627fa065c0350195055e062810c82630314098810c82a30b344c8413184460622065c13101960b44009850f133504c6062810d0196088c0e440cb806a027c065845f025301cc00f40cb813e117c28780ca82372cf48e38bc481eb088c50040cb813e150c06282d301960314137810c8197027c17387a0818b006c001801e815b007c52091cb143d02ae0f5815703e1027e8bf809e8143007c0038a3d132a1c0c517409f8196495404f85ed013e007c0508a19147633643748992813f1bcc8dd8281013e028600f82c31489027e00f8a2d14a2296c51d816902290266103899480e702640a8844f00e6)))) (q (q (q (ReplayFast.packedGroup 6 0x30e00189d0817b000c5c240bb80062c4205bc003173902d60018b8e815f000c58040ad80062b52054c0031595029e0018be0814b000c5e540a3800630ea050c00316b9027e0018be48133000c5d44093800630fa044c003179d020e0058017053e14ea03fc0f908b901de03f924b00ee17cc25590bb010501de03f924b00ee1e2c148821f06fe08ec044835904cd022611d83dd04ae0cb42fb808384f2033a03fc07f07ba0ef413881d10da6492c11d835902da0e0a03fc23b00fe0a3c2f5808306b2097a041c0a7023a48d203fd24b0bd608ec13880f7014e21bc9219031246a101c10e90810b92098a03bc2710cc23e2a039c21b07723e1410c90c280e30df43b4406180de10ba02ac00317ad0136102800305922f5a024c003185a0016001851317f6000c002851300aa49d40248109009a01c48b1806080e3000c1d28afd154a2b7c2ae80ba80c3000c695806106720b345c24061800619240388b10809b01542898005009a016c001827d1a5649d4084806100e20b1c93740718a960e9480492d10b8a03943bd877d0c421ccc34b814905d61dc405180bd0e3a0b1c3ad4061800648f42878b54800b01240c685130ada46ec67781bf000a013202dc00315e90016948800503c90136001804c80ab4a1c024c0030a26015402d8c05059a01241638b7901d2050202dc0030a260154944807100b648e491e82cd00e603dc03b814d00c2464c370863300fa3ee41be80b70672143c60e407d80062e143458ba480ef000c5ac8b5d050e2ce2039c0032512018c0a68061058e1b845f0868b178101c60018071058e2b2c07b85eb059a2ae2038c00325120e9491c923d059a01c407b83dd00e605fc0748ba880e7000c5ac8b5d1622156c37186331f7101c600182c7246d018e0018b5916ba41ac58e40618006314c03f8c2280b7000c57e8b01154a080c56f4055800608040ff804d973a0afc5eb40498006300c59590a917d500fe00185da8013000c2ed801a800f001c004803f0776466a01fc00703fe000c02680092342012400381d1007e176a026c00300120d9c00391a102b607446d78049231e3dd487d85290bb609c41f2856b1b0614aa024c0030012468450640418aca1672014c6750069002628980030052001c0048beb00922fbc0f38205111a30045bc8c050a8e01043f4404980060b444f74009800e11440018029001227ba014c00708a200a201ec00324cd00a60148011000e07fc0018b4f00060eac2ae80bb183100a60018007003633bc2ed40098bb633bc003c51300060024003814113c200660018160800f000c00480070052079c446803d00322fac6008c0500e6151c3f48b79008320341d786251b1d00f6001888d007a058400189bf13f242a450a403d800627bc5f58b2b180a037c31c86e4806b43c436c403180062fea014c003001200a40b0801a800f0ac48b08003001200a40b383bb02b6216433580310bb6000c4df8a03142a28442ae83a5000d00c61dd815b06b60b6486181d1216a02a48c74029800627bc1628bee8013144c0018bd7058e002200dc003141900260018009005200c42ed81e722c2006c01987e9101a3d9c5a480128067000c626401b8006308c00d8c1c8063000c5018a1520d6079c4068583142100a6001888d185900960018c188043000c5a7400980120b4400fc0030a262832004c5130011006e8af8b488013000c5eb82c90011004e0018c448023000c616400980060eac50189e1137e079c2ae888d1422285433a80078a8e44b4651400586b6065412091b6800700840ff8011000a001c0618003004a006c004850f05a2016a004c01b000a030c010918d004a00242a18011006626dc0098b2e803700140618021231a000c0048543002200cc2aa90a909ee3d9c0d18ad90762053c31180a480130084002800704e2030c8c683b9001215cc37c8d211a460592008c005018600848c68025001200444e082d1168500460028007018600848c68573004a002437c8d211a463df42a180330aaa0044168814713f5004600280c300660094010918d001228141128c0e800b00d400f80050036004466c8b74803f00140248028800b007c00880030012001200fc0290022008400f83b500623e4401e9221164d00f60088029003e0ed401080311f22150c00189a70d822a62018c0330aaa00a4010801f076a150c0088003001227c42e18ad68053006c00882d117d9006e00889ea800b001450d4013879a1a2c24e85e8802300d402080110a1e004c2ab801b0a8a15e43df87c110121ccc31f8029009200c400487e906e2474c4cb40298aae15142bc87c10e6618fc3e587830f7e20240018009011244a417280ad06be177200dc0310082004400985430aae15e43df88090a1e000c3f48a1d021e00a454d40138082143c00d804d0a1e000c00480131451006e02080110a1e006c13f80090bfe1d4c53a80cb14f9006e001800914522b8457580610bba0152008c011003600f42a280630aae15e43e087330c7e012403891cb148901c67b387330c7e04544c840638022006c01e804d809201dc13f4049804201c42ee403d8022006c01e80490a86155c2bc87c11ece0134009800306a6285a026c00308a901261aa8f93004100f60018009135e00f42ee8353157500f61aa8003001226bc01085551f26035200dc01b0023) (ReplayFast.packedGroup 6 0x2c119414589e605120afc2d10035055607f815f0f2e043a067c155019d07968d581e48127139c04941e5850213fc0cd41e3807a006a048c5090b0e1604877408b8122022c01141e18cae196476c400d806a003476541df830604520eec02b0035062600c8030819f033c19c80de8127119c0c48035806a245c049419599b2006a03ec6571dcd00d661281dd006a132c0494035806a3102023c34b05f900ee2048194806b0b44503803b008e00d41d181df1822109403e802e83bf19a40eec2c71799011e0238b44806b024c289802f03ba06cc049804709fe1b2c01a81b3182206ac598884a83bb024c8a28aec839f0cf41e383a50f2e073a0cac4f9021902060be833d25f9010618b832701dd00ee1668b92806b2d140e083c5008206540ee81df058e4aa4166803b01020cdc0f08b730a6600d45cb41e1a2a6101456841df8ef63d8c9658c3c83bb28848a982cd14850656086802f03820e9413d8409066e0b444e58fa1080a27a2020c2cd0082290c1638a550a6649345414041878a0b343cb80410e7a1df496592a9172a2fdc19b82fc80830e94020827b187901062a583a50e6607740db813b1ece053c1e28797059a193c7e88195172e01045b94195832a2fca026c02b009a006a0ecc3a3205e053c335861f0bea321409d81e10bf5073e2e2888723f6021c072865d0c1e1a243a741c387ca0dd4157418d831a070c60b41c993b6484c40641af86a20f5c1f783811039068e05d8fd10131055619e833f0291017602e831b0345052e168801080bb475c02d8505005e06bc012833b05aa34c41d581c9039a050c38b805d0e62084c1408033079a1dc4135831d02ca187c1da8296825348f406286450295031e0aa80c7025106be0d78030839306bc0188505005e475c0ff805b002205860b08796837b06a400d41af835e06d600c801a835f4a1c0d4800907b23d6a0d4c6e9034707fc0cdc011032f0b1c02a41938a960e9436d831d0326201c09d8783058e100c0a8819586961d1a0c9c31d028606461638140831f18e48ca8fd1226a145c40641898312149c2d881bc81d731e4075418d838605e45a641898a4e062422084331c1d0626704843b1e39021e1e3808682730edc194411f858e058405487970281046607a82c702a901fe03f80b5058e0562076c45d245e008a061c33b01a90276070809902b604842d380bc80ff0b0c16680a4808f01fc04982c7008d01fe3748c2480fb144c04940478dd2144c88e804700fa4a1c2848bdf14b22f1c5ed807f25162ef203fc7e910261e0c20182cd00fe2b1a040cac322a62d9203fd15316d101f6023911d09f22f4a023c04709fe44745ea4047a50e144c01780470dfe0df488e928b25b6135442185130c6212e40d8807d17862ed419e8887159a15348a28f4f013a144436386cb0832020403c871b17a101f694584a7223a089c5dd4047a23a2f12020c5130a660f141d28041170628fc395827b0e7a01f43998ab3105614245c040418a6607b40d586f1110200ba01ac6dd07d200d455983bb008201fc0768c6b005e0b1c08c911d008e030a08cc5990df203ce0b28eec81872d845b5817d16c22dac5b4868b023d01fe1dd86dd07d201fc2a6840d1a4a213203fc03f01850106585803515660b1c02092a900fe13045b3407f80fa048485480bc80fb4684017833d16fd01062af82c7078e1dec7b1880903e645cc0ba868316ce046403e91a11736070c0174035806a010407982c700fe2c0c05d82d9102a17540ba8683023e1424586407f858e13040ac851300fe28ea079cb0f058e13045b540419736010405e8b070a2628fc03fc17b25963f4439e864f25d101061d287e92152204c05d87832086144c51540358a960e9403f80f3021a103416889c701861fa401a88130cd61e0c8218991200a0102079c0f3058e2d9a079c3a5223a03cc09080bd0fd2203440987330f060e2c82180b1035a056a03fd28b00fe0434835855b22e61a0c210407f869e0b6440687331ece0a3434b8f7307020b1c09d866b05a20c2494589c30442205403f85cc823f156c215917282271bdc2da40f19cbe3a240db8f1881df0c5c6f081bb1c8503ae6678c5f036a3392063c1510c8a0502060ceb91be606ec728408985aa050c17a4073827201ca015c1890a0a030402480970a0a06241b783b90a2a023410d8cbb1f9e08a403d80890cca00ac07780c70c4e03ac08f85010ada1be476b8df7086e3b2a075c12d022603c4059408981d60b1c04441898a0a1ba401092df004a0ed41b783ef07b600cc854811a81831e4c04b80c9077a03040f1418185fe0cbc32a865b1e8905fe287813082ef045467181468007000c6b3402f800600ba0b8c0030ba505b60018a8e82d7000c9444169800649aa0b2c0031a6d058e001922c82c3000c68e415f800628da0adc003149505660018b6c82af000c58e4155800629720a8c0031781052e0018ade8293000c5f541478006303209fc003184504ce0018a8c8263000c619412980062f72093c00318a104860018ba4823b000c5ac411b8006312208ac003186d04460018c52821f000c552410380062ce207fc003165503e60018b4081eb000c53d40eb8006309a074c003124503860018b7881bf000c53540dd8006300a06dc00317dd03560018c04819f000c53940cb80062a4a062c003144d)) (q (ReplayFast.packedGroup 6 0x7e1008242800f007c4f5802913fe001c1708a0e800f00ec4fa801b000e26ec85480388077007c4f5802901c627fa014c007137600ec2af802913560e8c03289f51b86053c040864f23f5020600f89eb000e26ec01d855f005226ac417806513ea073c0178367033a27341d18dc30a961f7439881d880cb00ec01489ab000e26ec00f89eb069e01947bd808504e62772032c0291356001c4dd803b003e27ac1a789cd081a488c200403b8036283c2998a0f010227d2014c0071376006c0148a0f0a6604044fa4029803e27ac1d2801b234200bc00389bb084a27d416c834f005220247e5919307ba08c2014c01f13d6006c8d0802f000e26ec1d2842513ea059c5048547069e0b641f487fb0db219ac2608c851939007e00f80071376006c0148a0f0a6607944fa8a0b0aba18ec4d5819100ca27fa014c0071376006c01489ff05ee00ec5044029803600a401cc4ff141500a600389bb0abe0f4c00d817b0b4e08d44fa81391355001e00d8029005e001c4f5803913ea475c50585090362282201cc00713d600a4017801b0a12191450440078036001c08989fe8053006c00389ff0052044c4f54029803644e44fa800713fe023c5078c6314160c6c4d5854b076214240148a08800f021c4f580e5141e006c003802f03421e8c4fa89ab06f60652003c0e5141e0574086808713d60f1c00d85652272001c4fa89ab06720b5434587e912420734406880f02ea00e43b381fd06420f8c15189dc82bb021c4f591d713ea068407d40878036021c01791a11356152c0728a0f227227d41b3815d021a1fa440687331ece053c0ec887482bb021c07dc505005d021e0728a0f0036021c4d5872118d627d450491ef14160b340ae89cc810f03945078087067a27d4023819481cb006c04080fa810f1e8c1e383a3105e006c07288870b8a16f450484f9021a156c1ff80870c1e179c17841a18102283c00d86450b4e282427c8a0a8103020400fc01f005d020600d83c103220cf44438a0909f202040864191803626ac0c889bb06861ca42f88195859a27320c8c9ab02030e940f2810d046615740d0802e81030ec400d810113ea02042848a08820314cc00d408f8202023c4e64101859a16fc4ff40fb8a6627d2025c04b025d03b6906907680ef0084004802480a3055c0048150807b09d4106906080633c440c88f0a801300248f180310012000c0f7857103c600f408080fb07361a7c0df835901ae137c076847f090e10542868198807b1ca4004c00900a200c427e81a9021a006c18d803d009a00bc0c487170e62202403b805520d600ca028c1ff00120c6c01e805103520652028c159013200c427e81210ab6002418d803d0a9606a465181b5101a03843998c8704c500260d48008806306a40da803103524584028802f03ca04340d88012826304c40d880da80a306a4028800884c74584017405180260c6c0d48051003648f40c440e381c6006a082c10500b507c612a82b4813711e404d8ec71dc607c4768424384863c9212bc37d226109460b2831c849716340cc42479bd608146f842078496091c10382051c01092e7838dff006a3c4a123cdfb03d63c22122ce81040e39ea100c24503da080470542459c22081c78f41f59bee3b2c0fa8ed6846f385c79881f51e4d08ae1158dee81c71bdc07142259d963b840f68ed683f33b9c1028ee0833f43dc069812e833309140cc8ec503da3b3a0ccc20503f23b020b8c0e302e2016a0c8c1f51c05057e03b805480e7011c06a40038022057c677800303ca0d6c024853700e601fa001ccef0005037638b80dc8007016c0018171808e01fa0a1c0a501f204541e7872b0e7a3d9c7bd8f7f0169000e0a18003005e016c0b8833f032105c62a580f903ca04ca001c003028706a4112801a820b050c0c44003820a016c0f2817101f2000c0aa41718a96065c099c0f5014a036c3d98114820b016c0da81e50352041407a80a5022a03e4929873d1ece3dfc18f80b4820b0ec400183eb0efa0c7c03f40af8cc61b3a054c6f303c500f60288105015206bc00d803d0de602ba082c18505862aca028c6e900360d4409980a9020a1eec11d8f5d0b9a067c0cc8277004600f4359805082671ba4164801a819f033c11f80f4825306a401081790049037e0648664818b3e4c0a840ad815a0314099923d01bd02b60098129029202b40c4882b00361cc40d48f6301fe08dc82280dd03ca05c2094c129002509167668ec303e23b62121ce1503ea3cba120c37d20dd08fe06781470676036a11cc479056d043e0a582cf009a02da057c10f234a02ba11bc0ff19c60522111c23b044508ce003810c84530da411484b284573b6401a8ec2844f099c134807b09ce080e1018226845309a4049c07b0125089e6f58df103e237b2110c3330441089616882c90149088e16482cf02b1080e1018ec503ea3b3a101c203006a3b02110c07b0661087e10f82ab054e39d210fce2f055238c210cc5f91f79085e6fb8ecb040e3b8210ac1652405032e08880a1013e494c065418186ba0602108c1e5024100fe0f2803e806b110c01a4209893600d2103c4410069081621f8034840710f401a4201887600d20fcc439006907d621b803483e310d401a41ed886600d20f5c445006903b61ef80ec81070ef4041418b86ca062a044c3a9011102ae2a780aa83d3) (ReplayFast.packedGroup 6 0x25c013822904d23ecc3a8810704590016001801900360014017835b006e024c282803b012e099c1348051009500de02d8019003606bc28285bf009a00dc04f82c3013100de0268019003616fc0d7803f006e018c3f780ba806f152c00c801b009a06bc02a80e7016d00a602d854b0762000c0498ee700fa194c02c400581f600bc0028029009a00ae02a82c3016d00a600280190036000c04b8049256201fa002c0190036016c01f8029000a03e403280530175001602d8029006e006400d803d000a00ac014811501b6006400d80b51efe1fec4028f630e22464406c81ad0162447c0bf403d80b600a401b80190036025c00192b1007a0b3405b403d8052006400d809700064ac4023818b0796152c1d8805d07ca0dbc133823d04d2084c117803f022a02d47bf86250ff6200c4028f630eca1d7c388919101b206b4058828903b609ac1bc813b05720c940e5914d06ea1a0c09b82dc806f01dc0a340298032006c1b7803f0b7e0134814839d0702152c0148103017a00dc09f40298032006c1b785bf0a9640a41c0839d009a00fc014811d0242044401bc62501a20162014c01900360dbc2df918d20520e041eb804d007e00a4050809901aa3dfc3fd88051ec61c448c880d9035a02c488f850f024d00a601f87e90ab620344088f670e823dfc05d803701c200a48c840278006006400d80970965000e0548002804300fc010400380060174033803f03ca05b40d586c71ce1000e0018f590006009c11d8019003600f40b8839100fd00f600182d9004e093c12986bd1eae024a001c027047602a403f8027049e00f405480270476093c12a825300ce016c04980031d7e37dc08c81b905da00c2033c505004e006400d80970c1a01ec01586c700d5011e01f8037059a03e40ef8146806f00fc05d80bd03060482013c0b3004e00fc00c801b04ba025c12d803703ca00bc0339255007a016c04e91630632050c30f8192807b006400d83bd01bd00de013825b0166182c12e803700e2017201bc019003600fc01e803700b6061437c8d9b05da203403980bf008e47d407f40bf8df2492c0b8819701b502ce3639039016602fc1ee807e817f009c12e80b30d8e1824305808900fe0aec0f8907b01e5019e34f83e103ca019c19840b38d8e009c00c801b012e182412e860b007e02a402e81e5005e05b40d5807f1cee0f940e18d35047d02a6363903880cf0cb416f80668127000c37c4053807e3dfc3fd8f63059a05dc07c4031807e03fc06a83350281009e01380310d9240e2018c19b004e006400d803104b2014c12b917080a7009c029803f01760dbc1ac836506d6056c070805d016a10241084053804e00c43128eed0d92009a018c5c90062014c840853080a7326c3cf81c280631724018907b0c52185c8ce8052806300c41b5805c806309c400c881d0035009e01880710032006c12f80270b9218240498293017d024e8f291f70f3e185c0e18053822e0172018c07104be009c018860d00a60a4c03f405380321be400d812f024a11ec7e681f4806301c400c801b04be009c049829322b60874097812500a611ec2e480190036183431385a90056035c06786c70061024e2cc802784be1b1c10a85cf0c1a08747e6802700e31b1c1fb4027863218343048071004e006400d802b005e027400186f9042d009e304860d00e2006400d8319005600bc013809308f2027400186f903e9027601f801900360174067812903ca416a049c019003600ac017805b0d560adc052814102be0582013c6090032006c23f80b308da009c17184b5019901c600c801b077a0324637812f024a01c414d852308fe09d401e802700ba1a54377408f826603e2046d293010d022634c924e810300fc040408781ea04c408a4085807e008413d811a810303fc17b8b4a80ef006400d82cd017a0196107808d00090176008805d005e00fc1d28021004a1094019405d8032006c04b806500ba006437c8505003600ac1b7824904d201ec035c59902ca08dc2878fe080cb491402ec6f90a0a01741b7826700321be400d802b0c1a01942cc816500fe3f3411b80f70471019600c801b00561f6c03f405d8032006c0158051049e012a028c0190036128403d859902ca3f3411b404b8a1e1454049403f803206f201dc01903b900e6022804a801305ac0048162805303641d481cd05aa40dc34587e9206a203411783111ece0acc7bf815880330064087802e8033052c00c8109007204340d9802900b604140c4803b059e0b240548051013a00fc1da829d063a1c5c30f87350ec6017404485a7042644cc04f405d82061eec0a8405180760b3c164830f0012014491f80ba807f04240148105031200ec02d81e3063a195c01f833b00ed00fe72386c91c9d00ee01d83550212078c37983d50052062402d83a9020a0b3c04083ef0d06152c1da81c9013100ee014810903c600e4086818900b605ec2ae86f302d208d2014c0190212078c01c810d03660c6c2dc816d035600ec16782c90de6027403583370052031201dc039063616e4084810d0312040c2d380a1059245fc0ab403980ba008401f803900760f541aa806481030f541f7837f076a088c1964065820a016c1f783b504a100ee2dc803e807300e40f28032807300fc00c81b3007213f405640399a2e00640d984fd1076031a014d0a90185))) (q (q (ReplayFast.packedGroup 6 0xac0c680610b46009c0e981fb108612042a490848043000c009800d0062114c014821903024b72000c00d002600bc00180290056000422b87c90032004401081d1241a03ba00cc003005200343e48457002600ac00c801b241a00fc01c402180021b1c0138025002b003400180290f92005422b86c3002600bc0158009008211c402b920d07e200f433383bb229634a2000c00d002600bc0228003000200d40208ce5003f004400d8033004200a4015847100ae00f409a9187015d000600680030052004c000800900850006001800d005201bc82c801f0006000474382051d1500060018001006e3a04742864b1d0500de1028e6a803f0114732400d808a000c023800d009e1b1c02680470052007c08688430052013c35c800d008e004c017804500ba063200fc013005e05ec0be80651666013c0018045001a1b1c00f804f002600bc01b86c7001a011c001802b1086016a032c04f0d720034023804500bb0cc4363800300b900de02786c70d7200340238013005e01140018029006e0634198805d84aa007a027c00d008a000c0cc400d80420114001800d005200240868013005e013c02386b9005a136475981b70372392c6f68255241e0cc40348053a13a0632027c0211ce2011e0228003009e011c01081f4808f0024001802900263ffc007813d210e074c02984750022006c0198021005200ac023805080a700a4009800300123ffc09e81d3001e421c02f83df003600cc0158255011211d4029404f808a000c0cc86c7044901160018029002600ac8758045009e0172031c42d1ce1017601780d30081013e09e8418808b000c0158fe10026000c027800900660174022872480bb000c01584e704d1013e009805d0006018c022804f0071018e001802b08310176001802b033d01360268e7e808701bc22b807b0085016e076800506ad00c60088c79006100e60178005007237ba023c4d1028a1b3a01ac047048a00d40f58e78807339340dd8eb48063006c03c803100ae06cc01c40598d8e001a02bc02708e20142018c01b0066415c2388051005e00c480d405580b2015402b405980aa3d1a02bc6531e95015632b864f1e91014e80d8051802214f2026ce7d03da3a1a025c0eb005d012675a8eb7040a3ac2023cde51bc608146f34039826e11ec23b87d2800300e41ae805700521b1c0308000807300e4002802100561b1c3f3822a807300241ae8039005210bc0378075025900e601c86c7000100e601c880a807f115c2d5812c8003092c000403d8122000201dc16f000100de2f280008067160400040318a160002015c509000100a627f8000804f158400040258b1e0002010c58d000100762c480008037161c00040198a9a0002009c513000100460008511038100262518000800f3ed400040058412001a001c5110003000c00490330001000e02a80090002006400d801100b616e49498003000a009432280128007006400d80090002004402d80c92602009c2dc803f000a06cc00180831f7e31bc291801d030e00840a480d502f2465440890390e82082c36581f71f66434406c806d043d004601080270006000413e8019002203a40c780d48023008400280270e2e1cc4404802a801300440cb8027001201740018001000a06cc01f8019003600a404080ab02a900a6013803300ba4934000401d804e000400c801b006e00741f4805d006600a41d283bd01920b1c02a8f8b18de3f0c30f853f23d9007601b80270006000400281b30032006c01d801d022a028c043817b00520cd405580a4803b00ec01b8027000a06cc01f8019003606bc00e80310e623d8c40480cb0e56465405340318076006400d85b900b606bc01b8003000a00c40bd80dc8063009c00180050e2e00c201dc027006e05340008005036600fc00c801b00ba05b40b481f30e822044012803b232a3f4485486332276029a01dc027006500de01380030002001401f80a1023a03fc0d885a71696040c01b818501f100de01f80190006009c00080050366006c004929302a9009e00080270742004401b83ab03ca001419f8084806f0004013801900360e8400180db058e0ff402a40278002495400080190036458c00281b3000608fc0f28027074a0212013c0270032000c00080050366023400d4027800600140d9803f00b6047c2a5808e80070d9400080030032006c10d8cbb004e02c4064812300b607840e3402ba32a00ca013c00107720a6200ec3cf07a6027a000c165004e00ac90283d71eb600ac00c801b0002009c902903901ee00741b5802b2052481200ec02b07ae006400d81af0b3200140d98003007e0e041db83ed025a04ac0568fd5003a48540d380f109fa00140d9803f02da196c7414001804e48140158019003606bc2cc800101ee00140d984a1038200dc01e8153007602b41bf838104824494239847d008e048c26280c0808f11f423986330032006c25081c1004e000401580f7000600fc07e81250116093404d84c7095e05d414281a2807b009c1b59204807740a40154037804e481486a802a804f40040154005805e006400d80030076001401380b920020172013c07f000b001401781e706da009c01b81c50a0a000c11340378a2a00ba013c3b706da446c1fc838702e616fc98085151e9e14141db8019003640a40f390c903d2013400180190036) (ReplayFast.packedGroup 3 0x436680030052004c01580050406001c3188418800f0d6400040058002000c014835900bd000602280030052004c015802f001a01ec0108001000a006c00e8019000e0ccc03086cf0b46165c3408011009206dc0fc8e4880230c041304007840e06e41238dee800b00440108001001a004c0178003005200140128007002a007a012c02f044211ec029401f800a0084000800d002600bc020801f000f34140dc8c5e800b001435a8006800b01640108001000600a4006807b002600bc01280270076000c0108045002600bc0008207037200146f7402786620632012c0030052003403d8021066200440008013005e)) (q (ReplayFast.packedGroup 2 0x152003c0030036001401580130052000400380330012002c02b84790d961b3425b859b0b52189c02a400b83ae07440ea804b241a008a004c4710012003c005929d085e01442cb85a1012a069431540078036002403087ad0b46003c08584b700ad001600280010d7600b400486cb0052018c08640058012) (ReplayFast.packedGroup 1 0x6000436586cd1185000e0148003000a001c0008017085e11e436586cd06ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27425 : (runProg 6 (evenMask 217) (s27425,get4 s27425 0) p27425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h38 h56 h62 h64 h80 h84 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s27425 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z776,Z4852,Z776,Z776⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5633,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2617 113),Z6833,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z162 u20 20),Z4130,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u24 Z1107 24),Z5014,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2016 103),(R Z6028 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2997 u126 126),Z7371,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u103 Z344 103),Z4394,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1353,Z5186,Z1353,Z1353⟩,⟨(R u108 Z2275 108),(R (R Z6298 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3320,Z7610,Z3320,Z3320⟩⟩,⟨⟨Z530,Z4675,Z530,Z530⟩,⟨(R u93 Z1486 93),Z5447,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 Z2466 108),Z6552,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3993,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z923 84),Z4911,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1765,Z5697,Z1765,Z1765⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z6936 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u1 Z195 1),Z4200,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,(R (R Z5064 u38 38) u102 102),Z1148,Z1148⟩,⟨(R u103 Z2063 103),Z6090,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3034 124),(R (R Z7413 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z386,Z4448,Z386,Z386⟩,⟨Z1382,Z5235,Z1382,Z1382⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3375,Z7742,Z3375,Z3375⟩⟩,⟨⟨Z556,Z4751,Z556,Z556⟩,⟨(R u29 Z1502 29),Z5488,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2511 113),Z6592,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4051,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z970 84),Z4955,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1831,(R (R Z5760 u38 38) u102 102),Z1831,Z1831⟩,⟨(R u103 Z2830 103),(R (R Z7080 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z276,Z4232,Z276,Z276⟩,⟨(R u24 Z1204 24),Z5104,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2158 u44 44),Z6148,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3091 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z466,Z4494,Z466,Z466⟩,⟨(R Z1436 u60 60),Z5263,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 Z2330 45),Z6416,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3465,(R Z7811 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z593,Z4783,Z593,Z593⟩,⟨(R u29 Z1554 29),Z5527,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2529 49),Z6660,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4085 u38 38) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4979,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u108 Z1859 108),(R (R Z5972 u16 16) u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2921 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z314,(R (R Z4334 u38 38) u102 102),Z314,Z314⟩,⟨(R u93 Z1293 93),Z5137,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2217 108),Z6218,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z501,(R (R Z4595 u38 38) u102 102),Z501,Z501⟩,⟨(R u124 Z1452 124),Z5419,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6512,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3560⟩,⟨⟨Z696,Z4821,Z696,Z696⟩,⟨(R u93 Z1592 93),Z5572,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2577 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4869 u38 38) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5656,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6842,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z167 u20 20),Z4143,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1120,(R (R Z5024 u38 38) u102 102),Z1120,Z1120⟩,⟨(R u103 Z2024 103),Z6046,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z3017,Z7383,Z3017,Z3017⟩⟩,⟨⟨Z353,Z4402,Z353,Z353⟩,⟨Z1357,Z5211,Z1357,Z1357⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z6310 u16 16) u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3326,Z7691,Z3326,Z3326⟩⟩,⟨⟨Z537,Z4706,Z537,Z537⟩,⟨(R u93 Z1490 93),(R (R Z5455 u38 38) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2473 108),Z6560,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3635⟩⟩,⟨⟨⟨Z35,Z4006,Z35,Z35⟩,⟨Z927,Z4920,Z927,Z927⟩,⟨(R Z1791 u39 39),(R (R Z5718 u38 38) u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z6941 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z226 65),Z4206,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1155 24),Z5088,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2107,(R (R Z6110 u16 16) u80 80),Z2107,Z2107⟩,⟨Z3044,(R (R Z7418 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨(R Z402 u88 88),Z4452,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1400,Z5241,Z1400,Z1400⟩,⟨(R u109 Z2316 109),Z6362,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3417,Z7770,Z3417,Z3417⟩⟩,⟨⟨Z560,Z4757,Z560,Z560⟩,⟨(R u29 Z1506 29),Z5502,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2515 113),(R Z6600 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4062,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z988,Z4960,Z988,Z988⟩,⟨Z1845,(R (R Z5802 u38 38) u102 102),Z1845,Z1845⟩,⟨(R Z2835 u120 120),(R (R Z7192 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z287,Z4251,Z287,Z287⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5109,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u108 Z2175 108),Z6160,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z3096 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z476,Z4516,Z476,Z476⟩,⟨Z1440,Z5271,Z1440,Z1440⟩,⟨(R u45 Z2336 45),Z6428,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3491,(R Z7839 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u108 Z611 108),Z4802,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1564 29),Z5536,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2549 113),Z6673,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4094,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4985,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1871,Z5992,Z1871,Z1871⟩,⟨Z2942,(R (R Z7299 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z329,Z4350,Z329,Z329⟩,⟨Z1311,Z5143,Z1311,Z1311⟩,⟨(R u108 Z2222 108),Z6252,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3258,(R (R Z7480 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z506,(R (R Z4602 u38 38) u102 102),Z506,Z506⟩,⟨(R u84 Z1456 84),Z5424,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2420 109),Z6524,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3581⟩,⟨⟨(R Z721 u80 80),Z4828,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1606,(R (R Z5589 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u49 Z2587 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4884,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,(R (R Z5663 u38 38) u102 102),Z1736,Z1736⟩,⟨(R u49 Z2688 49),(R Z6855 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4155 u38 38) u102 102),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1139,Z5046,Z1139,Z1139⟩,⟨(R u103 Z2028 103),Z6064,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z3023 u60 60),(R (R Z7400 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z360,Z4424,Z360,Z360⟩,⟨Z1362,Z5217,Z1362,Z1362⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z6316 u16 16) u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3337,(R Z7704 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z544,Z4736,Z544,Z544⟩,⟨(R u93 Z1494 93),Z5463,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2496 49),Z6572,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4015 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z957 u20 20),Z4926,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1818,Z5732,Z1818,Z1818⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z7064,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z247,Z4211,Z247,Z247⟩,⟨Z1193,Z5092,Z1193,Z1193⟩,⟨(R u109 Z2121 109),Z6128,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z7434 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4470,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1410,Z5248,Z1410,Z1410⟩,⟨(R u109 Z2320 109),Z6382,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3451,(R Z7790 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z564,Z4770,Z564,Z564⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5515,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2519 113),Z6612,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4071,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1023 84),Z4967,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1851,Z5846,Z1851,Z1851⟩,⟨(R u56 Z2846 56),(R (R Z7197 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z296 u102 102),Z4316,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5117,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2180,Z6178,Z2180,Z2180⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7456 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z486,(R (R Z4520 u38 38) u102 102),Z486,Z486⟩,⟨(R u84 Z1444 84),(R (R Z5284 u38 38) u102 102),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6436,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3500⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4808,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1568 29),Z5550,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2553 113),Z6680,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4102,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),Z4995,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2004 103),Z6000,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u62 Z2963 62),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u103 Z333 103),Z4374,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1323,(R (R Z5158 u38 38) u102 102),Z1323,Z1323⟩,⟨Z2230,Z6260,Z2230,Z2230⟩,⟨(R u124 Z3296 124),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z510,(R (R Z4619 u38 38) u102 102),Z510,Z510⟩,⟨(R u29 Z1469 29),Z5432,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2424 109),Z6534,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3589⟩,⟨⟨(R Z746 u16 16),Z4837,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1654 u88 88),Z5607,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2591 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3975,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,Z4907,Z908,Z908⟩,⟨(R Z1760 u102 102),(R (R Z5675 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2719 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z185,Z4188,Z185,Z185⟩,⟨(R Z1144 u88 88),Z5060,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2048,Z6078,Z2048,Z2048⟩,⟨(R u124 Z3029 124),(R (R Z7405 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4434 u38 38) u102 102),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1370,Z5228,Z1370,Z1370⟩,⟨(R u45 Z2297 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3357,Z7718,Z3357,Z3357⟩⟩,⟨⟨Z550,Z4740,Z550,Z550⟩,⟨(R u93 Z1498 93),(R (R Z5474 u38 38) u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2507 113),Z6584,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4031,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z962,Z4936,Z962,Z962⟩,⟨Z1824,Z5742,Z1824,Z1824⟩,⟨(R u56 Z2796 56),(R (R Z7074 u16 16) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z264,(R (R Z4220 u38 38) u102 102),Z264,Z264⟩,⟨(R Z1198 u88 88),Z5097,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2136,Z6136,Z2136,Z2136⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z7439 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z455,Z4486,Z455,Z455⟩,⟨Z1414,Z5253,Z1414,Z1414⟩,⟨(R u109 Z2325 109),Z6408,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3458,Z7806,Z3458,Z3458⟩⟩,⟨⟨Z573,Z4774,Z573,Z573⟩,⟨(R u93 Z1531 93),Z5522,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2525 49),Z6624,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4076,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1030 84),Z4972,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u108 Z1855 108),Z5960,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7219,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z300,Z4322,Z300,Z300⟩,⟨(R u93 Z1281 93),Z5127,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,Z6198,Z2209,Z2209⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7462 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z496,(R (R Z4555 u38 38) u102 102),Z496,Z496⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5298,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2386 45),Z6496,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3506⟩,⟨⟨Z671,Z4815,Z671,Z671⟩,⟨(R u93 Z1582 93),(R (R Z5558 u38 38) u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2557 113),(R Z6712 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4119,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1083 93),Z5006,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2009 103),Z6014,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 Z2975 124),Z7354,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z340,Z4384,Z340,Z340⟩,⟨Z1341,Z5172,Z1341,Z1341⟩,⟨(R u108 Z2269 108),Z6278,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7589,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z518,Z4655,Z518,Z518⟩,⟨(R u29 Z1477 29),Z5438,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6540,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3613⟩,⟨⟨(R Z771 u80 80),Z4844,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5619 u38 38) u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),Z6810,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3877,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4854,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5638,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2626,(R Z6838 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R Z164 u20 20),Z4132,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u24 Z1108 24),Z5020,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2019 103),Z6030,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2999,Z7372,Z2999,Z2999⟩⟩,⟨⟨(R u103 Z345 103),Z4398,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1354,Z5208,Z1354,Z1354⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z6300 u16 16) u80 80),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3321,(R Z7611 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z531,Z4676,Z531,Z531⟩,⟨(R u93 Z1487 93),Z5448,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2467 108),Z6554,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3998,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z924 84),(R (R Z4912 u38 38) u102 102),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1786 u39 39),Z5701,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z6937 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u1 Z200 1),Z4202,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1149 24),Z5067,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 Z2065 103),(R Z6098 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3035 124),(R (R Z7414 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z392,Z4449,Z392,Z392⟩,⟨Z1383,Z5236,Z1383,Z1383⟩,⟨(R u109 Z2313 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3382,Z7743,Z3382,Z3382⟩⟩,⟨⟨Z557,Z4753,Z557,Z557⟩,⟨(R u29 Z1503 29),Z5493,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2512 113),Z6593,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4052,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z972 84),Z4956,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1834,(R (R Z5796 u38 38) u102 102),Z1834,Z1834⟩,⟨Z2831,(R (R Z7173 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z281,Z4234,Z281,Z281⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5105,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R Z2159 u44 44),Z6150,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z7445 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z471,Z4510,Z471,Z471⟩,⟨(R (R Z1437 u20 20) u60 60),Z5267,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6418,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3467,(R Z7817 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u108 Z600 108),Z4799,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1555 29),Z5531,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2530 49),Z6662,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4086 u38 38) u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4980,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u108 Z1862 108),Z5974,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2927 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z321,(R (R Z4335 u38 38) u102 102),Z321,Z321⟩,⟨(R u93 Z1299 93),(R (R Z5139 u38 38) u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2218 108),Z6222,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7474 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z502,(R (R Z4596 u38 38) u102 102),Z502,Z502⟩,⟨(R u84 Z1453 84),Z5420,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2411 109),Z6516,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3566⟩,⟨⟨(R Z718 u80 80),Z4825,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1593 93),Z5576,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2578 49),Z6769,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4870 u38 38) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5657,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z6847 u64 64),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u84 Z173 84),Z4146,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1127,(R (R Z5028 u38 38) u102 102),Z1127,Z1127⟩,⟨(R u103 Z2025 103),Z6050,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z3018,(R Z7387 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z354,Z4418,Z354,Z354⟩,⟨Z1358,(R (R Z5213 u38 38) u102 102),Z1358,Z1358⟩,⟨(R u108 Z2281 108),(R (R Z6312 u16 16) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3327,(R Z7696 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z539,Z4707,Z539,Z539⟩,⟨(R u93 Z1491 93),Z5457,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2475,Z6561,Z2475,Z2475⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4008,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z929,Z4922,Z929,Z929⟩,⟨(R u103 Z1796 103),(R (R Z5719 u38 38) u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z6944 u16 16) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4207,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1158 24),Z5089,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2110 109),Z6114,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3051,(R (R Z7419 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4466,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1407,Z5242,Z1407,Z1407⟩,⟨(R u109 Z2317 109),Z6366,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3422,Z7771,Z3422,Z3422⟩⟩,⟨⟨Z561,(R (R Z4759 u38 38) u102 102),Z561,Z561⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5509,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2516 113),Z6606,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1017 84),Z4961,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 Z1846 108),(R (R Z5806 u38 38) u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 Z2841 56),(R (R Z7193 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z290,Z4252,Z290,Z290⟩,⟨(R u24 Z1215 24),Z5110,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u108 Z2176 108),Z6164,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z477,(R (R Z4517 u38 38) u102 102),Z477,Z477⟩,⟨(R u84 Z1441 84),(R (R Z5278 u38 38) u102 102),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6430,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3493,(R Z7845 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R Z612 u80 80),Z4803,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1565 29),Z5537,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2550 113),Z6674,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4095,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,Z4986,Z1042,Z1042⟩,⟨(R (R Z1894 u38 38) u39 39),Z5994,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2946,(R (R Z7301 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u103 Z330 103),Z4366,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1317,Z5147,Z1317,Z1317⟩,⟨(R u108 Z2223 108),Z6254,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3260,(R (R Z7481 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z507,(R (R Z4603 u38 38) u102 102),Z507,Z507⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5425,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2421 109),Z6528,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3585⟩,⟨⟨Z722,(R (R Z4829 u38 38) u102 102),Z722,Z722⟩,⟨(R (R Z1629 u16 16) u64 64),Z5593,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2588 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,Z4888,Z883,Z883⟩,⟨(R Z1737 u38 38),Z5666,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2708 113),Z6857,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4156 u38 38) u102 102),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1140,Z5050,Z1140,Z1140⟩,⟨(R u103 Z2029 103),Z6066,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z3024 u60 60),(R (R Z7401 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u24 Z363 24),Z4426,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1363,Z5221,Z1363,Z1363⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z6318 u16 16) u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3339,Z7706,Z3339,Z3339⟩⟩,⟨⟨Z545,Z4737,Z545,Z545⟩,⟨(R u93 Z1495 93),(R (R Z5464 u38 38) u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2497 49),Z6578,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4016 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z958 u20 20),(R (R Z4928 u38 38) u102 102),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1819,Z5733,Z1819,Z1819⟩,⟨Z2787,(R (R Z7069 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z249,Z4212,Z249,Z249⟩,⟨(R Z1195 u88 88),(R (R Z5093 u38 38) u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2122 109),Z6130,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3083 124),(R (R Z7435 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4471,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,(R (R Z5249 u38 38) u102 102),Z1411,Z1411⟩,⟨(R u109 Z2321 109),Z6384,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3452,Z7803,Z3452,Z3452⟩⟩,⟨⟨Z565,Z4771,Z565,Z565⟩,⟨(R u93 Z1527 93),Z5516,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2521 113),Z6614,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3722⟩⟩,⟨⟨⟨Z88,Z4072,Z88,Z88⟩,⟨(R u84 Z1024 84),Z4968,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u108 Z1852 108),Z5856,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7199 u16 16) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R Z297 u102 102),Z4317,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1254,(R (R Z5118 u38 38) u102 102),Z1254,Z1254⟩,⟨Z2187,Z6184,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7458 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z488,Z4531,Z488,Z488⟩,⟨Z1445,Z5292,Z1445,Z1445⟩,⟨Z2382,Z6440,Z2382,Z2382⟩,Z3501⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4812,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1569 29),(R (R Z5552 u38 38) u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2554 113),(R Z6688 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4103,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),Z4997,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2006 103),Z6008,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u62 Z2964 62),Z7324,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z334,Z4376,Z334,Z334⟩,⟨Z1327,(R (R Z5159 u38 38) u102 102),Z1327,Z1327⟩,⟨Z2231,Z6262,Z2231,Z2231⟩,⟨(R u124 Z3297 124),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z511,(R (R Z4620 u38 38) u102 102),Z511,Z511⟩,⟨(R u29 Z1471 29),Z5433,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2435,Z6536,Z2435,Z2435⟩,Z3591⟩,⟨⟨(R Z747 u16 16),Z4838,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1655 u80 80),(R (R Z5608 u38 38) u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2602 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3976,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z920 84),Z4908,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1761 u102 102),(R (R Z5679 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2720 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4193,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1145 u88 88),Z5061,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 Z2049 56),Z6082,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3030 124),(R (R Z7406 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4435 u38 38) u102 102),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1376,Z5229,Z1376,Z1376⟩,⟨(R u45 Z2298 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3359,Z7733,Z3359,Z3359⟩⟩,⟨⟨Z551,(R (R Z4742 u38 38) u102 102),Z551,Z551⟩,⟨(R u93 Z1499 93),(R (R Z5475 u38 38) u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2508 113),Z6586,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4032,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z967 84),Z4952,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1825,Z5746,Z1825,Z1825⟩,⟨(R u103 Z2827 103),(R (R Z7076 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z268,Z4226,Z268,Z268⟩,⟨(R Z1199 u88 88),Z5101,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2146,Z6138,Z2146,Z2146⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z7440 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z459,Z4487,Z459,Z459⟩,⟨Z1416,Z5257,Z1416,Z1416⟩,⟨(R u109 Z2326 109),Z6410,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3460,(R Z7807 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z579,(R (R Z4775 u38 38) u102 102),Z579,Z579⟩,⟨(R u93 Z1532 93),(R (R Z5523 u38 38) u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2526 49),Z6654,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4078,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1031 84),Z4973,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1856,Z5964,Z1856,Z1856⟩,⟨(R u56 (R u24 Z2859 24) 56),Z7267,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z302,Z4326,Z302,Z302⟩,⟨(R u93 Z1286 93),(R (R Z5129 u38 38) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2210 u44 44),Z6202,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7464 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z497,(R (R Z4556 u38 38) u102 102),Z497,Z497⟩,⟨(R u124 Z1449 124),Z5302,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2394 45),Z6498,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3517⟩,⟨⟨(R Z693 u16 16),Z4816,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1583 93),Z5566,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2558 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4120,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1091,Z5007,Z1091,Z1091⟩,⟨(R u103 Z2010 103),Z6016,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z2976 124),Z7356,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4385 u38 38) u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1347,Z5177,Z1347,Z1347⟩,⟨(R u108 Z2270 108),Z6280,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3317,Z7597,Z3317,Z3317⟩⟩,⟨⟨Z519,Z4656,Z519,Z519⟩,⟨(R (R u29 Z1483 29) u61 61),Z5442,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6546,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3614⟩,⟨⟨(R Z772 u80 80),Z4848,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1659,(R (R Z5620 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2614 113),Z6829,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3878,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4858,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5646,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2628,Z6839,Z2628,Z2628⟩⟩,⟨⟨(R Z165 u20 20),Z4136,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u24 Z1111 24),(R (R Z5022 u38 38) u102 102),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2021 103),Z6034,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z3011,Z7373,Z3011,Z3011⟩⟩,⟨⟨(R u103 Z346 103),Z4399,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1355,Z5209,Z1355,Z1355⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z6306 u16 16) u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3323,Z7688,Z3323,Z3323⟩⟩,⟨⟨Z535,Z4690,Z535,Z535⟩,⟨(R u93 Z1488 93),Z5449,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2469,Z6556,Z2469,Z2469⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4002,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z925 84),Z4915,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1788 u39 39),(R (R Z5708 u38 38) u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z6938 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u1 Z207 1),Z4203,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1151 24),Z5068,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R Z2082 u102 102) u120 120),Z6106,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3038,(R (R Z7415 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4450,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1386,Z5237,Z1386,Z1386⟩,⟨(R u109 Z2314 109),Z6350,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3385,(R Z7747 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z558,Z4754,Z558,Z558⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5494,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2513 113),Z6596,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4055,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z979,(R (R Z4957 u38 38) u102 102),Z979,Z979⟩,⟨Z1837,(R (R Z5797 u38 38) u102 102),Z1837,Z1837⟩,⟨(R u103 Z2832 103),(R (R Z7188 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z284,Z4235,Z284,Z284⟩,⟨(R u24 Z1209 24),(R (R Z5106 u38 38) u102 102),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u108 Z2166 108),Z6154,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z7447 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z472,Z4511,Z472,Z472⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5268 u38 38) u102 102),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2333 45),Z6420,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3488,Z7833,Z3488,Z3488⟩⟩,⟨⟨(R u108 Z606 108),Z4800,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1556 29),(R (R Z5533 u38 38) u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2531 49),Z6666,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4087 u38 38) u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1039 84),Z4981,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1863,Z5988,Z1863,Z1863⟩,⟨(R u113 Z2933 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4336 u38 38) u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1304,Z5141,Z1304,Z1304⟩,⟨(R u108 Z2219 108),(R (R Z6234 u16 16) u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3237 u61 61),(R (R Z7477 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z503,(R (R Z4599 u38 38) u102 102),Z503,Z503⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5421,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2412 109),Z6520,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3572⟩,⟨⟨(R Z719 u80 80),Z4826,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1594 93),Z5580,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2579 49),Z6771,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4871 u38 38) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1726,Z5658,Z1726,Z1726⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6848,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u84 Z175 84),Z4152,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1128,Z5037,Z1128,Z1128⟩,⟨(R u103 Z2026 103),Z6060,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z3020 u60 60),(R Z7391 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u24 Z356 24),Z4420,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1359,Z5215,Z1359,Z1359⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z6313 u16 16) u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3331,Z7697,Z3331,Z3331⟩⟩,⟨⟨Z541,Z4733,Z541,Z541⟩,⟨(R u93 Z1492 93),Z5458,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u108 Z2478 108),(R Z6568 u64 64),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4012,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,Z4923,Z934,Z934⟩,⟨(R u103 Z1809 103),(R (R Z5720 u38 38) u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z233 65),Z4208,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1160,Z5090,Z1160,Z1160⟩,⟨(R u109 Z2115 109),Z6118,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3079 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4467,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1408,Z5246,Z1408,Z1408⟩,⟨(R u109 Z2318 109),Z6368,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3430,Z7774,Z3430,Z3430⟩⟩,⟨⟨Z562,Z4761,Z562,Z562⟩,⟨(R u29 Z1508 29),Z5510,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2517 113),Z6608,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4068,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1018 84),Z4965,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1848,(R (R Z5810 u38 38) u102 102),Z1848,Z1848⟩,⟨(R u56 Z2843 56),(R (R Z7194 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z294,Z4313,Z294,Z294⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5114,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u108 Z2177 108),(R (R Z6173 u16 16) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R (R Z7453 u16 16) u80 80),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z478,(R (R Z4518 u38 38) u102 102),Z478,Z478⟩,⟨Z1442,(R (R Z5279 u38 38) u102 102),Z1442,Z1442⟩,⟨(R u109 Z2359 109),Z6432,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3495⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4804 u38 38) u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1566 29),(R (R Z5542 u38 38) u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2551 113),Z6676,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4099,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),Z4991,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5996,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u62 Z2952 62),(R (R Z7304 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z331,Z4370,Z331,Z331⟩,⟨Z1321,(R (R Z5148 u38 38) u102 102),Z1321,Z1321⟩,⟨(R u108 Z2224 108),Z6256,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3261,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z508,(R (R Z4604 u38 38) u102 102),Z508,Z508⟩,⟨(R u124 Z1458 124),Z5426,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6530 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3586⟩,⟨⟨Z724,Z4831,Z724,Z724⟩,⟨Z1645,(R (R Z5599 u38 38) u102 102),Z1645,Z1645⟩,⟨(R u49 Z2589 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3922,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z906 u20 20),Z4897,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1758,(R (R Z5673 u38 38) u102 102),Z1758,Z1758⟩,⟨(R u113 Z2713 113),(R Z6862 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u84 Z183 84),Z4162,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1142 u88 88),Z5058,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2030,Z6070,Z2030,Z2030⟩,⟨(R u124 Z3026 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u24 Z365 24),Z4427,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1368,Z5222,Z1368,Z1368⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z6320 u16 16) u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3351,Z7707,Z3351,Z3351⟩⟩,⟨⟨Z546,Z4738,Z546,Z546⟩,⟨(R u93 Z1496 93),Z5467,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2505 49),Z6580,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4028,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z959 u20 20),Z4931,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1821,Z5737,Z1821,Z1821⟩,⟨(R u56 Z2789 56),(R (R Z7072 u16 16) u80 80),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z258,Z4216,Z258,Z258⟩,⟨(R Z1196 u88 88),Z5095,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2128 109),Z6132,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R Z7436 u16 16) u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4472,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,Z5251,Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z6386,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3454,Z7804,Z3454,Z3454⟩⟩,⟨⟨Z567,Z4772,Z567,Z567⟩,⟨(R u93 Z1528 93),Z5520,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2523 49),Z6616,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4074,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1025 84),Z4969,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u108 Z1853 108),Z5954,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R Z7200 u16 16) u80 80),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R Z298 u102 102),Z4318,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u29 Z1255 29),Z5122,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,Z6194,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7459 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z491,Z4535,Z491,Z491⟩,⟨(R u124 Z1446 124),Z5293,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2383 45),Z6444,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3503⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4813,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),(R (R Z5553 u38 38) u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2555 113),Z6696,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1077 93),Z5001,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2007 103),Z6010,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u62 Z2965 62),Z7328,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u103 Z335 103),Z4378,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1328,(R (R Z5160 u38 38) u102 102),Z1328,Z1328⟩,⟨Z2235,Z6270,Z2235,Z2235⟩,⟨Z3300,(R Z7521 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z512,Z4650,Z512,Z512⟩,⟨(R u29 Z1473 29),(R (R Z5434 u38 38) u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6537,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3595⟩,⟨⟨(R Z748 u16 16),(R (R Z4840 u38 38) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5610,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3978,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z921 84),Z4909,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1762,Z5688,Z1762,Z1762⟩,⟨Z2731,(R (R Z6917 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u84 Z187 84),Z4194,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1146,Z5062,Z1146,Z1146⟩,⟨(R u56 Z2050 56),Z6086,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3031 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z380,Z4442,Z380,Z380⟩,⟨Z1380,Z5230,Z1380,Z1380⟩,⟨(R u45 Z2301 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3372,Z7735,Z3372,Z3372⟩⟩,⟨⟨Z554,Z4744,Z554,Z554⟩,⟨Z1500,(R (R Z5476 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u113 Z2509 113),Z6588,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4048,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z968 84),Z4953,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1828,(R (R Z5755 u38 38) u102 102),Z1828,Z1828⟩,⟨Z2828,(R (R Z7077 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R Z270 u38 38),Z4227,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1200,Z5102,Z1200,Z1200⟩,⟨Z2156,Z6140,Z2156,Z2156⟩,⟨(R u124 Z3089 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z460,Z4490,Z460,Z460⟩,⟨Z1419,(R (R Z5259 u38 38) u102 102),Z1419,Z1419⟩,⟨(R u109 Z2328 109),Z6412,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3462,Z7808,Z3462,Z3462⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4777,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1534 93),Z5525,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2527 49),Z6656,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4079,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1035 84),Z4974,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1857,Z5968,Z1857,Z1857⟩,⟨(R u49 Z2895 49),(R Z7271 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z305,Z4330,Z305,Z305⟩,⟨(R u93 Z1287 93),Z5131,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2211 u44 44),Z6210,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3211,(R (R Z7465 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z498,Z4588,Z498,Z498⟩,⟨(R u84 Z1450 84),Z5306,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2395 45),Z6500,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3524⟩,⟨⟨(R Z694 u16 16),(R (R Z4817 u38 38) u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1590 93),Z5567,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,(R (R Z6733 u16 16) u80 80),Z2575,Z2575⟩,Z3823⟩⟩,⟨⟨⟨Z141,Z4123,Z141,Z141⟩,⟨Z1095,Z5011,Z1095,Z1095⟩,⟨(R u103 Z2011 103),Z6020,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u124 Z2987 124),(R Z7361 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4387 u38 38) u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1348,Z5178,Z1348,Z1348⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6288,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3318,Z7606,Z3318,Z3318⟩⟩,⟨⟨Z522,Z4671,Z522,Z522⟩,⟨(R u93 Z1484 93),Z5443,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6548,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3615⟩,⟨⟨(R Z773 u80 80),Z4849,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5624 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2615 113),Z6830,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4859 u38 38) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5654 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6840,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z166 u20 20),Z4138,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1114,(R (R Z5023 u38 38) u102 102),Z1114,Z1114⟩,⟨(R u103 Z2022 103),(R (R Z6042 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3012,(R Z7376 u64 64),Z3012,Z3012⟩⟩,⟨⟨Z347,Z4400,Z347,Z347⟩,⟨Z1356,Z5210,Z1356,Z1356⟩,⟨(R u108 Z2279 108),(R (R Z6309 u16 16) u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3325,Z7689,Z3325,Z3325⟩⟩,⟨⟨Z536,Z4692,Z536,Z536⟩,⟨(R u93 Z1489 93),Z5453,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 Z2472 108),Z6558,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4004,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,Z4916,Z926,Z926⟩,⟨Z1789,Z5712,Z1789,Z1789⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z6940 u16 16) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z221 65),Z4204,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1154 24),Z5072,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z2084 45),Z6108,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3043,(R (R Z7417 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨(R Z401 u80 80),Z4451,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1394,(R (R Z5238 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u109 Z2315 109),Z6358,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3399,(R Z7762 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z559,Z4755,Z559,Z559⟩,⟨(R u29 Z1505 29),Z5498,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2514 113),(R Z6598 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4056,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,Z4959,Z980,Z980⟩,⟨(R Z1840 u44 44),(R (R Z5801 u38 38) u102 102),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u103 Z2833 103),(R (R Z7191 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z285,Z4250,Z285,Z285⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5108,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2171,Z6156,Z2171,Z2171⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z7448 u16 16) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z475,Z4512,Z475,Z475⟩,⟨(R (R Z1439 u20 20) u60 60),Z5270,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6426,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3489,(R Z7836 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u108 Z607 108),Z4801,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1557 29),Z5535,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2532 49),Z6668,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4088 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z4982 u38 38) u102 102),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1867,Z5990,Z1867,Z1867⟩,⟨(R u113 Z2939 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z328,Z4347,Z328,Z328⟩,⟨Z1307,Z5142,Z1307,Z1307⟩,⟨(R u108 Z2220 108),Z6238,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3242,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z504,(R (R Z4600 u38 38) u102 102),Z504,Z504⟩,⟨(R u124 Z1455 124),(R (R Z5422 u38 38) u102 102),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6522,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3575⟩,⟨⟨(R Z720 u80 80),Z4827,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1595 93),Z5587,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2586 49),Z6773,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4875 u38 38) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1735 u38 38),Z5662,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2682 49),Z6850,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z178,(R (R Z4154 u38 38) u102 102),Z178,Z178⟩,⟨Z1138,Z5042,Z1138,Z1138⟩,⟨(R u103 Z2027 103),Z6062,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z3022 u60 60),(R (R Z7398 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u24 Z359 24),Z4422,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1360,Z5216,Z1360,Z1360⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z6314 u16 16) u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3333,Z7699,Z3333,Z3333⟩⟩,⟨⟨Z543,Z4734,Z543,Z543⟩,⟨(R u93 Z1493 93),Z5459,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2485 u80 80),Z6570,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4013 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,Z4924,Z936,Z936⟩,⟨Z1815,(R (R Z5724 u38 38) u102 102),Z1815,Z1815⟩,⟨(R (R Z2785 u102 102) u126 126),Z7055,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z244,Z4210,Z244,Z244⟩,⟨Z1190,Z5091,Z1190,Z1190⟩,⟨(R u109 Z2116 109),Z6120,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3080 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4468,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1409,Z5247,Z1409,Z1409⟩,⟨(R u109 Z2319 109),Z6378,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3434,(R Z7775 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z563,Z4767,Z563,Z563⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5512 u38 38) u102 102),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2518 113),Z6610,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4070,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1019 84),Z4966,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u108 Z1849 108),Z5842,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7196 u16 16) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R Z295 u102 102),Z4314,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5115,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u108 Z2178 108),(R (R Z6174 u16 16) u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3100 124),(R (R Z7455 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z483,(R (R Z4519 u38 38) u102 102),Z483,Z483⟩,⟨(R u124 Z1443 124),(R (R Z5280 u38 38) u102 102),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2362 109),Z6434,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3498⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4806,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),Z5546,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2552 113),Z6678,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1065,(R (R Z4993 u38 38) u102 102),Z1065,Z1065⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5998,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2953 62),(R (R Z7305 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z332,Z4372,Z332,Z332⟩,⟨Z1322,Z5150,Z1322,Z1322⟩,⟨(R u108 Z2225 108),Z6258,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3263,(R (R Z7484 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z509,(R (R Z4618 u38 38) u102 102),Z509,Z509⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5430,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6533,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3587⟩,⟨⟨(R Z745 u16 16),Z4833,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5603,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z907 u20 20),Z4906,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1759 u102 102),(R (R Z5674 u38 38) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2714 113),(R Z6877 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u84 Z184 84),Z4167,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1143 u88 88),Z5059,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u56 Z2047 56),Z6072,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3028 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u24 Z369 24),Z4428,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1369,(R (R Z5226 u38 38) u102 102),Z1369,Z1369⟩,⟨(R u108 Z2290 108),(R (R Z6326 u16 16) u80 80),(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3352,(R Z7711 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z548,Z4739,Z548,Z548⟩,⟨(R u93 Z1497 93),Z5472,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2506 113),Z6582,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4030,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z960 u20 20),Z4932,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1822,Z5738,Z1822,Z1822⟩,⟨(R u56 Z2792 56),(R (R Z7073 u16 16) u80 80),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z261,(R (R Z4219 u38 38) u102 102),Z261,Z261⟩,⟨(R Z1197 u88 88),Z5096,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2133,Z6134,Z2133,Z2133⟩,⟨(R u124 Z3085 124),(R (R Z7438 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4476,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z5252,Z1413,Z1413⟩,⟨(R u109 Z2324 109),(R Z6398 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3456,Z7805,Z3456,Z3456⟩⟩,⟨⟨Z568,Z4773,Z568,Z568⟩,⟨(R u93 Z1529 93),Z5521,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2524 49),Z6618,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4075,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1029 84),(R (R Z4970 u38 38) u102 102),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1854,Z5958,Z1854,Z1854⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R Z299 u102 102),Z4320,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1278,Z5126,Z1278,Z1278⟩,⟨Z2205,Z6196,Z2205,Z2205⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z492,Z4552,Z492,Z492⟩,⟨(R u84 Z1447 84),Z5297,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2385 45),(R Z6448 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3505⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4814,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),(R (R Z5554 u38 38) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2556 113),Z6704,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4118,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),(R (R Z5003 u38 38) u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2008 103),Z6012,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2970 u60 60),(R Z7352 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u103 Z336 103),Z4382,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1330,(R (R Z5164 u38 38) u102 102),Z1330,Z1330⟩,⟨Z2241,Z6272,Z2241,Z2241⟩,⟨(R u124 Z3309 124),Z7580,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z513,Z4654,Z513,Z513⟩,⟨(R u29 Z1475 29),Z5436,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6538,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3596⟩,⟨⟨Z750,Z4842,Z750,Z750⟩,⟨(R (R Z1657 u80 80) u88 88),Z5611,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3990,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z922 84),Z4910,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1763 u102 102),Z5693,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2734,(R (R Z6932 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z189,Z4198,Z189,Z189⟩,⟨(R Z1147 u88 88),Z5063,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2061 103),Z6088,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3032 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z383,Z4446,Z383,Z383⟩,⟨Z1381,Z5234,Z1381,Z1381⟩,⟨(R u45 Z2302 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3373,(R Z7740 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z555,Z4750,Z555,Z555⟩,⟨(R u29 Z1501 29),(R (R Z5480 u38 38) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2510 113),Z6590,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4050,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z969 84),Z4954,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1830,(R (R Z5756 u38 38) u102 102),Z1830,Z1830⟩,⟨(R u103 Z2829 103),(R (R Z7078 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z275,Z4231,Z275,Z275⟩,⟨(R u24 Z1203 24),Z5103,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2157 u44 44),Z6146,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z465,Z4492,Z465,Z465⟩,⟨Z1425,Z5262,Z1425,Z1425⟩,⟨Z2329,Z6414,Z2329,Z2329⟩,⟨Z3463,Z7809,Z3463,Z3463⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4779,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1553,Z5526,Z1553,Z1553⟩,⟨(R u49 Z2528 49),Z6658,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4080,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4978,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u108 Z1858 108),(R (R Z5970 u16 16) u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2907 49),Z7278,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z308,(R (R Z4333 u38 38) u102 102),Z308,Z308⟩,⟨(R u93 Z1292 93),Z5133,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2212 u44 44),Z6214,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7466 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z499,(R (R Z4594 u38 38) u102 102),Z499,Z499⟩,⟨Z1451,Z5418,Z1451,Z1451⟩,⟨(R u45 Z2398 45),Z6504,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3531⟩,⟨⟨(R Z695 u16 16),Z4819,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1591 93),Z5571,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2576 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3830⟩⟩,⟨⟨⟨Z159,Z4124,Z159,Z159⟩,⟨(R u24 Z1099 24),(R (R Z5012 u38 38) u102 102),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 Z2013 103),Z6024,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z2988 124),(R Z7369 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z343,(R (R Z4388 u38 38) u102 102),Z343,Z343⟩,⟨Z1350,Z5182,Z1350,Z1350⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z6294 u16 16) u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3319,Z7609,Z3319,Z3319⟩⟩,⟨⟨Z524,Z4674,Z524,Z524⟩,⟨(R u93 Z1485 93),(R (R Z5445 u38 38) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6550,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3616⟩,⟨⟨(R Z774 u80 80),(R (R Z4850 u38 38) u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5632,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2616 113),Z6831,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27425 ok27425)
