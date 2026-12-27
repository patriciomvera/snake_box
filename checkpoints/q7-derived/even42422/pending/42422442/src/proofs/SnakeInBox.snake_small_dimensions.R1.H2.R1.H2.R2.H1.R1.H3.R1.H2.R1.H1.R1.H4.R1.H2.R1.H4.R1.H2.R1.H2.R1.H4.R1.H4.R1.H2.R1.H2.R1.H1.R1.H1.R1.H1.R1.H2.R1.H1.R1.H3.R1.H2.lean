import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s25272 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297942718657935556624) (lf 57349) (lf 57349)) (node (lf 7046733833) (lf 891797947766325260) (lf 7046733833) (lf 7046733833)) (node (lf 57729796874309) (lf 90169885884436) (lf 57729796874309) (lf 57729796874309)) (lf 132507192090799)) (node (node (lf 5033287691) (lf 1277980) (lf 5033287691) (lf 5033287691)) (node (lf 3288719377) (lf 90170355744804) (lf 3288719377) (lf 3288719377)) (node (lf 134704470319301) (lf 15838576688) (lf 134704470319301) (lf 134704470319301)) (lf 135805122822326)) (node (node (lf 9731948684) (lf 100067235512366) (lf 9731948684) (lf 9731948684)) (node (lf 101717107859607) (lf 138004682096720) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321749) (lf 7305739405685070168100) (lf 6510321749) (lf 6510321749)) (lf 3440927)) (node (node (lf 118759605059720) (lf 138551887888456) (lf 118759605059720) (lf 118759605059720)) (node (lf 4362592303) (lf 828737103596027912) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 891813886658396216) (lf 15906676901) (lf 15906676901)) (lf 3309923))) (node (node (node (lf 4630585349) (lf 8855337954478412857360) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 1130522263255973902) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 108861718052886) (lf 128106595131529) (lf 128106595131529)) (lf 62129722695729)) (node (node (lf 10537246859) (lf 100066161770526) (lf 10537246859) (lf 10537246859)) (node (lf 3557187603) (lf 1130531060959739942) (lf 3557187603) (lf 3557187603)) (node (lf 65426915254295) (lf 134153572876356) (lf 65426915254295) (lf 65426915254295)) (lf 141304224686305)) (node (node (lf 10182981059645083369476) (lf 131953073193006) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953526455) (lf 6051171642093026263048) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 1098969576328527910) (lf 1826911) (lf 1826911)) (lf 3424567)) (node (node (lf 8117414155484147122316) (lf 8855401042256591503444) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11806208975238779568176) (lf 1044909887320621064) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577798375) (lf 1044942872669454404) (lf 16577798375) (lf 16577798375)) (lf 3482023))) (node (node (node (lf 1105927) (lf 7379409283991684235292) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 891797948437413910) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906414733) (lf 8560181045397803286550) (lf 15906414733) (lf 15906414733)) (lf 16577880275)) (node (node (lf 25840603750407) (lf 131951999451166) (lf 25840603750407) (lf 25840603750407)) (node (lf 64324987297813) (lf 138004682096688) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287332425) (lf 16509747280) (lf 53332287332425) (lf 53332287332425)) (lf 3318163)) (node (node (lf 47830836371475) (lf 138550545711156) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564827) (lf 118756383326216) (lf 1564827) (lf 1564827)) (node (lf 1585320401457315920) (lf 1107986671322202160) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293509)) (node (node (lf 98967590576260) (lf 1130485978969063432) (lf 98967590576260) (lf 98967590576260)) (node (lf 1459221259681832964) (lf 9395634188) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 128108541542600) (lf 8707908146763358076998) (lf 128108541542600) (lf 128108541542600)) (lf 3539325))) (node (node (node (lf 13355835527) (lf 98966515908636) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 16845930564) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 17181212708) (lf 5839167571) (lf 5839167571)) (lf 1135041812513980628)) (node (node (lf 9346855575561) (lf 9298023798844391161900) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759956) (lf 1130522266879852612) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827037) (lf 17181868148) (lf 1827037) (lf 1827037)) (lf 3178773)) (node (node (lf 118209782210711) (lf 138550679928886) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 747672310303211528) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 17180524592) (lf 1990887) (lf 1990887)) (lf 3178841)) (node (node (lf 1035927981531652230) (lf 1130522262853320712) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117661167575174) (lf 17181032462) (lf 117661167575174) (lf 117661167575174)) (node (lf 132507057873069) (lf 1108019656671526992) (lf 132507057873069) (lf 132507057873069)) (lf 7379409277394614468624)))) (node (node (node (node (lf 155659) (lf 100065222246416) (lf 155659) (lf 155659)) (node (lf 7046897673) (lf 698140415144149006) (lf 7046897673) (lf 7046897673)) (node (lf 57729259970569) (lf 127553281785876) (lf 57729259970569) (lf 57729259970569)) (lf 1080995317913796782)) (node (node (lf 7453250302387237781643) (lf 117658213859356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362477613) (lf 1044925283906158628) (lf 4362477613) (lf 4362477613)) (node (lf 134704470204565) (lf 2097200) (lf 134704470204565) (lf 134704470204565)) (lf 2072701)) (node (node (lf 3422724115) (lf 8855301942174068244526) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 1130533263338471512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 8560172045895129923620) (lf 6241820701) (lf 6241820701)) (lf 3309861)) (node (node (lf 1286299) (lf 123158724870216) (lf 1286299) (lf 1286299)) (node (lf 516151) (lf 882780299124572168) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 1062950674377605176) (lf 1892455) (lf 1892455)) (lf 3211625))) (node (node (node (lf 4630683653) (lf 117657408552976) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 1107970730014720014) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044945627757707400) (lf 134150485868566) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 13577312604388730732592)) (node (node (lf 9731940485) (lf 9298023791147809767454) (lf 9731940485) (lf 9731940485)) (node (lf 12148170899) (lf 1130537658029604902) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 118760544075846) (lf 119311441748119) (lf 119311441748119)) (lf 141304157569248)) (node (node (lf 117110136283283) (lf 105565196386356) (lf 117110136283283) (lf 117110136283283)) (node (lf 499763) (lf 7969633025762309292040) (lf 499763) (lf 499763)) (node (lf 778327) (lf 8560118003799113007142) (lf 778327) (lf 778327)) (lf 3522875)) (node (node (lf 10551960982613777399822) (lf 138552693194836) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187618913452080) (lf 140746615816200) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16040911047) (lf 8560262135479863541828) (lf 16040911047) (lf 16040911047)) (lf 3252619))) (node (node (node (lf 4764803079) (lf 9297870667660967264284) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763674252) (lf 1071941933532561430) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 129755929673868) (lf 9076843001849941131286) (lf 129755929673868) (lf 129755929673868)) (lf 2007157)) (node (node (lf 87420906365063) (lf 8855220876281263800364) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025198314593222676) (lf 17181925424) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441764553) (lf 134154915053656) (lf 119311441764553) (lf 119311441764553)) (lf 3547567)) (node (node (lf 10671546515) (lf 9298023804341949300790) (lf 10671546515) (lf 10671546515)) (node (lf 2056371) (lf 135249057988616) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942040) (lf 1044942872669356080) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3260743)) (node (node (lf 1026919682631049348) (lf 747682759421771784) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13490495621) (lf 135249326424076) (lf 13490495621) (lf 13490495621)) (node (lf 7315742795) (lf 9076897071433748742214) (lf 7315742795) (lf 7315742795)) (lf 3441023))) (node (node (node (lf 7305658333200028598407) (lf 7822239228152575868956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131404458745999) (lf 2056272) (lf 131404458745999) (lf 131404458745999)) (node (lf 16309215443) (lf 11140726822) (lf 16309215443) (lf 16309215443)) (lf 1135041811574325428)) (node (node (lf 44531361898505) (lf 117659287601196) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 972886381565771846) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 7969741127546529169444) (lf 1810587) (lf 1810587)) (lf 3326229)) (node (node (lf 14563860629) (lf 131954281152576) (lf 14563860629) (lf 14563860629)) (node (lf 12953559213) (lf 9002758780282980319240) (lf 12953559213) (lf 12953559213)) (node (lf 7852597349) (lf 1071984262045827120) (lf 7852597349) (lf 7852597349)) (lf 3391835)) (node (node (lf 7046750245) (lf 1071941932593037320) (lf 7046750245) (lf 7046750245)) (node (lf 1646665) (lf 747675606690611214) (lf 1646665) (lf 1646665)) (node (lf 132507057823917) (lf 1153055659521900632) (lf 132507057823917) (lf 132507057823917)) (lf 6420241635954756255760)))) (node (node (node (node (lf 1204357) (lf 7379562399781945344016) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 747682759824424974) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745161) (lf 738671705970737172) (lf 57730333745161) (lf 57730333745161)) (lf 1974385)) (node (node (lf 15944059559941) (lf 7084324430306089467934) (lf 15944059559941) (lf 15944059559941)) (node (lf 62126769446957) (lf 137999849750566) (lf 62126769446957) (lf 62126769446957)) (node (lf 9002984002601856041108) (lf 134152767569976) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104664527037)) (node (node (lf 7748434236364146507923) (lf 117659421818926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 1130534363923857512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980386013) (lf 8707908128071660404772) (lf 16980386013) (lf 16980386013)) (lf 3457321)) (node (node (lf 1286173) (lf 131955623329876) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 9076680864566774104072) (lf 12953575607) (lf 12953575607)) (node (lf 7047274535) (lf 8707908139066776682552) (lf 7047274535) (lf 7047274535)) (lf 3309933))) (node (node (node (lf 13221568645) (lf 116557896908816) (lf 13221568645) (lf 13221568645)) (node (lf 90671650296583557193433100) (lf 1130531059751780372) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 181426532737034) (lf 9002749780780306956310) (lf 181426532737034) (lf 181426532737034)) (lf 132507124990184)) (node (node (lf 11610988677) (lf 9298059819944828796958) (lf 11610988677) (lf 11610988677)) (node (lf 16308920467) (lf 108862053597232) (lf 16308920467) (lf 16308920467)) (node (lf 8191327264458147414166) (lf 134153707094086) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141303352131776)) (node (node (lf 12147925125) (lf 109963242962996) (lf 12147925125) (lf 12147925125)) (node (lf 11584834534455200006170) (lf 8707538817509052563464) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101321375) (lf 9003056034351061729318) (lf 15101321375) (lf 15101321375)) (lf 3473729)) (node (node (lf 999903581552459926) (lf 131956428636256) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 8707908112678497615880) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15503777959) (lf 972886377069412422) (lf 15503777959) (lf 15503777959)) (lf 3187075))) (node (node (node (lf 4764917767) (lf 7822194192156302082076) (lf 4764917767) (lf 4764917767)) (node (lf 26941189316623) (lf 16845668388) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192777) (lf 107763145932836) (lf 62128917192777) (lf 62128917192777)) (lf 13724936101522781667380)) (node (node (lf 96217938911367) (lf 9297969755648862617644) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447573) (lf 1130522266074546232) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384969) (lf 130857453863016) (lf 14564384969) (lf 14564384969)) (lf 3178765)) (node (node (lf 12282224791) (lf 117659958689846) (lf 12282224791) (lf 12282224791)) (node (lf 9224227824150015983770) (lf 6789140484234552836104) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 1044943972181000240) (lf 843877) (lf 843877)) (lf 3244363)) (node (node (lf 100617059360903) (lf 828747552714588168) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 140746884251660) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 1062977062656868432) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 6346382602065745772560))) (node (node (node (lf 9731907719) (lf 7822284264148849655836) (lf 9731907719) (lf 9731907719)) (node (lf 1071961176664260750) (lf 15973179502) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 135251071254566) (lf 1744981) (lf 1744981)) (lf 7986798647)) (node (node (lf 44533509398541) (lf 116559775957036) (lf 44533509398541) (lf 44533509398541)) (node (lf 65424767508519) (lf 1130533262130511942) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826971) (lf 1153012775078117412) (lf 1826971) (lf 1826971)) (lf 3375389)) (node (node (lf 12416360585) (lf 9298113881832055013440) (lf 12416360585) (lf 12416360585)) (node (lf 12685058205) (lf 891787497708060680) (lf 12685058205) (lf 12685058205)) (node (lf 7852564549) (lf 1099008059235991600) (lf 7852564549) (lf 7852564549)) (lf 3375457)) (node (node (lf 3825524745) (lf 1130538755527983112) (lf 3825524745) (lf 3825524745)) (node (lf 40136939708425) (lf 140747018207246) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 1153055660595642472) (lf 15906676909) (lf 15906676909)) (lf 7822194185559232315408)))) (node (node (node (node (lf 80273610948740) (lf 105562780467216) (lf 80273610948740) (lf 80273610948740)) (node (lf 11611234443) (lf 891797947900542990) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125705) (lf 1098959680724140052) (lf 119310502125705) (lf 119310502125705)) (lf 62129856913489)) (node (node (lf 86321394720907) (lf 95668115193886) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583703057) (lf 91269867634726) (lf 7583703057) (lf 7583703057)) (node (lf 65426915254355) (lf 13153992772) (lf 65426915254355) (lf 65426915254355)) (lf 9445872513899808129212)) (node (node (lf 29139004465157) (lf 116559910174766) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362543159) (lf 1130537662727225452) (lf 4362543159) (lf 4362543159)) (node (lf 14832803997) (lf 9076897052742051069988) (lf 14832803997) (lf 14832803997)) (lf 3457327)) (node (node (lf 846763051944411276) (lf 1753174) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292319) (lf 8560181037701221892104) (lf 12819292319) (lf 12819292319)) (node (lf 7986798663) (lf 7969885260326791331908) (lf 7986798663) (lf 7986798663)) (lf 3309935))) (node (node (node (lf 11074183301) (lf 131951059927056) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 747682760361295894) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906463941) (lf 972859988790083606) (lf 15906463941) (lf 15906463941)) (lf 7986913395)) (node (node (lf 17043571204107) (lf 116558836432926) (lf 17043571204107) (lf 17043571204107)) (node (lf 31339638579221) (lf 127553751547952) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 15570108496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3219847)) (node (node (lf 117110136283269) (lf 116560312827956) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548443) (lf 101164197019656) (lf 1548443) (lf 1548443)) (node (lf 12986944728738600517712) (lf 101160438923312) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178821)) (node (node (lf 3557138469) (lf 1130480481410842632) (lf 3557138469) (lf 3557138469)) (node (lf 140750441906360) (lf 8781713103371979554824) (lf 140750441906360) (lf 140750441906360)) (node (lf 132506789404873) (lf 1107994367903793222) (lf 132506789404873) (lf 132506789404873)) (lf 3416479))) (node (node (node (lf 11208302727) (lf 95667980976156) (lf 11208302727) (lf 11208302727)) (node (lf 91276186993368266130636814) (lf 2056240) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1513262256791027728) (lf 127554355527716) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 139104664576181)) (node (node (lf 783713206245908618) (lf 9297978762848117375020) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702859460773) (lf 891820488761327684) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101272265) (lf 135255768875116) (lf 15101272265) (lf 15101272265)) (lf 3211535)) (node (node (lf 14429905047) (lf 9298113876334496874550) (lf 14429905047) (lf 14429905047)) (node (lf 8389140541) (lf 9002749773083725561864) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 129749620490288) (lf 1892581) (lf 1892581)) (lf 3244369)) (node (node (lf 100067236438150) (lf 891797947497889800) (lf 100067236438150) (lf 100067236438150)) (node (lf 1468229559387742214) (lf 9530114062) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 68727060930605) (lf 1071986461069115472) (lf 68727060930605) (lf 68727060930605)) (lf 7822122127965194256400))) (node (node (node (lf 13490069641) (lf 109961632350236) (lf 13490069641) (lf 13490069641)) (node (lf 35737416622125) (lf 16846340214) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135043605) (lf 13288128560) (lf 64327135043605) (lf 64327135043605)) (lf 135805928259798)) (node (node (lf 79724190736521) (lf 131952938975276) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855654) (lf 1130538759688732742) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056395) (lf 1044925280483147812) (lf 2056395) (lf 2056395)) (lf 3490077)) (node (node (lf 101165137297544) (lf 138551351017536) (lf 101165137297544) (lf 101165137297544)) (node (lf 16980091037) (lf 1098953083654111240) (lf 16980091037) (lf 16980091037)) (node (lf 15638241477) (lf 140753998102576) (lf 15638241477) (lf 15638241477)) (lf 3539297)) (node (node (lf 3288637449) (lf 747682759690207244) (lf 3288637449) (lf 3288637449)) (node (lf 57730333745223) (lf 1107963581578215438) (lf 57730333745223) (lf 57730333745223)) (lf 7584210991) (lf 7084333429808762830864))))) (node (node (node (node (node (lf 90117) (lf 98965710602256) (lf 90117) (lf 90117)) (node (lf 3825606665) (lf 85221547048972) (lf 3825606665) (lf 3825606665)) (node (lf 44535120437257) (lf 9932505108) (lf 44535120437257) (lf 44535120437257)) (lf 132507192058031)) (node (node (lf 9597722763) (lf 138548935098396) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622097) (lf 828752501791981604) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704738771141) (lf 15972810800) (lf 134704738771141) (lf 134704738771141)) (lf 2072827)) (node (node (lf 9731948680) (lf 7896026214343152943150) (lf 9731948680) (lf 9731948680)) (node (lf 135802102669479) (lf 135250333057104) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 8560118002699601379364) (lf 8389402717) (lf 8389402717)) (lf 3473695)) (node (node (lf 118759605043336) (lf 7896161336625625464904) (lf 118759605043336) (lf 118759605043336)) (node (lf 4362592287) (lf 8560117987306438590472) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 8560181064089500958776) (lf 16443547845) (lf 16443547845)) (lf 3342691))) (node (node (node (lf 1409392645) (lf 109960827043856) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 1044920335231418382) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906121) (lf 10066984982) (lf 128107668906121) (lf 128107668906121)) (lf 62129722499121)) (node (node (lf 11610988683) (lf 9297978755151535980574) (lf 11610988683) (lf 11610988683)) (node (lf 7717953587) (lf 1130533259983028262) (lf 7717953587) (lf 7717953587)) (node (lf 65426781003799) (lf 135253084520516) (lf 65426781003799) (lf 65426781003799)) (lf 141304224686273)) (node (node (lf 10537312403) (lf 138550143057966) (lf 10537312403) (lf 10537312403)) (node (lf 12953526453) (lf 6124958618387998687240) (lf 12953526453) (lf 12953526453)) (node (lf 6510338135) (lf 1107976775717486630) (lf 6510338135) (lf 6510338135)) (lf 3359035)) (node (node (lf 1302559) (lf 117661971955796) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 1062924286098538504) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257863) (lf 1062957271447371844) (lf 15638257863) (lf 15638257863)) (lf 3195253))) (node (node (node (lf 1006706695) (lf 7822131141761518780444) (lf 1006706695) (lf 1006706695)) (node (lf 846771849111306380) (lf 85222218137622) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15906611341) (lf 972859988790345750) (lf 15906611341) (lf 15906611341)) (lf 16577880243)) (node (node (lf 9961448974183116652550) (lf 9298239963929923944478) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93089501971846011145191444) (lf 138005084799024) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1549287205854937160) (lf 2097232) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3350935)) (node (node (lf 47830836371463) (lf 105565330604086) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056383) (lf 127552476479496) (lf 2056383) (lf 2056383)) (node (lf 1585320401323098192) (lf 891820483057057840) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3162439)) (node (node (lf 125356406571173) (lf 10402988040) (lf 125356406571173) (lf 125356406571173)) (node (lf 11953940565910847266820) (lf 9395896332) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 131957033582792) (lf 8781695123058330501190) (lf 131957033582792) (lf 131957033582792)) (lf 3359103))) (node (node (node (lf 11208417415) (lf 9297969746852769595420) (lf 11208417415) (lf 11208417415)) (node (lf 105015105872015) (lf 13288824902) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430150867) (lf 11140464678) (lf 14430150867) (lf 14430150867)) (lf 1135041812513980596)) (node (node (lf 26939175854093) (lf 109962706092076) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002839869819446395028) (lf 1130531062973005892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 747687701318516772) (lf 1810643) (lf 1810643)) (lf 3195157)) (node (node (lf 7896026205551422750854) (lf 109964048269376) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107757) (lf 7969741112153366380552) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 1044953867785797680) (lf 1990891) (lf 1990891)) (lf 3211609)) (node (node (lf 3288653861) (lf 1044920334828765192) (lf 3288653861) (lf 3288653861)) (node (lf 126457260597382) (lf 6125057700878335901710) (lf 126457260597382) (lf 126457260597382)) (node (lf 16980484331) (lf 8707908156658962727000) (lf 16980484331) (lf 16980484331)) (lf 86871082516496)))) (node (node (node (node (lf 1161938600137375748) (lf 7822239221555506102288) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10920724719606016802824) (lf 1130485979371716622) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 57730333810761) (lf 134150351650836) (lf 57730333810761) (lf 57730333810761)) (lf 131957436268718)) (node (node (lf 1155085) (lf 131951865233436) (lf 1155085) (lf 1155085)) (node (lf 3288702993) (lf 1107975678689460260) (lf 3288702993) (lf 3288702993)) (node (lf 9003002018649834406084) (lf 108863999754296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1711436585662906428)) (node (node (lf 10134659219) (lf 105564793733166) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1130534362850115672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369885) (lf 9002893903664964468772) (lf 8389369885) (lf 8389369885)) (lf 3309863)) (node (node (lf 1302683) (lf 131954818023496) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 7969876220142187741192) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 1071957873766563896) (lf 7449944167) (lf 7449944167)) (lf 3228009))) (node (node (node (lf 4630814725) (lf 131951059927056) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416805) (lf 1130538755930636302) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874296258696) (lf 135249997512726) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 132507192107241)) (node (node (lf 10537279629) (lf 109961766567966) (lf 10537279629) (lf 10537279629)) (node (lf 16308936883) (lf 1130538757541249062) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415303) (lf 127556637229126) (lf 135804250415303) (lf 135804250415303)) (lf 141304157569216)) (node (node (lf 10537312389) (lf 105565196386356) (lf 10537312389) (lf 10537312389)) (node (lf 499755) (lf 8707502788712033533960) (lf 499755) (lf 499755)) (node (lf 6376054815) (lf 1153022670817132582) (lf 6376054815) (lf 6376054815)) (lf 3350935)) (node (node (lf 86441664369572064459407374) (lf 123159664394326) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197744825) (lf 8560262102494514708488) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040911015) (lf 8707908145663846449220) (lf 16040911015) (lf 16040911015)) (lf 3277175))) (node (node (node (lf 1543626759) (lf 6641602571436743295004) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763625100) (lf 1107970730551590934) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 129757137682572) (lf 91270471270436) (lf 129757137682572) (lf 129757137682572)) (lf 68727329415221)) (node (node (lf 96216999387271) (lf 95669054717996) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973740197) (lf 1130512370469748792) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384981) (lf 135254426697816) (lf 14564384981) (lf 14564384981)) (lf 3178761)) (node (node (lf 12282159251) (lf 109963377180726) (lf 12282159251) (lf 12282159251)) (node (lf 1400987) (lf 17180983304) (lf 1400987) (lf 1400987)) (node (lf 140752589668572) (lf 1098986069003108400) (lf 140752589668572) (lf 140752589668572)) (lf 3293511)) (node (node (lf 1368103) (lf 1130494775062216712) (lf 1368103) (lf 1368103)) (node (lf 15369674949) (lf 6789140486433576091660) (lf 15369674949) (lf 15369674949)) (node (lf 7449960523) (lf 1044953867785797712) (lf 7449960523) (lf 7449960523)) (lf 3473791))) (node (node (node (lf 1122313) (lf 100066027552796) (lf 1122313) (lf 1122313)) (node (lf 855780147877691534) (lf 15570526312) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134419) (lf 118758396592166) (lf 14430134419) (lf 14430134419)) (lf 2023543)) (node (node (lf 44533509398543) (lf 131952938975276) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339772796967) (lf 1130522267014070342) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827027) (lf 8560036937906308562980) (lf 1827027) (lf 1827027)) (lf 3162391)) (node (node (lf 12416376969) (lf 1572928) (lf 12416376969) (lf 12416376969)) (node (lf 12953559197) (lf 1153012773199069192) (lf 12953559197) (lf 12953559197)) (node (lf 7047258181) (lf 1099005860212703280) (lf 7047258181) (lf 7047258181)) (lf 3490139)) (node (node (lf 3825606695) (lf 1130534357481406472) (lf 3825606695) (lf 3825606695)) (node (lf 44535120453701) (lf 8781397854696597929998) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980517101) (lf 8781713156148537688168) (lf 16980517101) (lf 16980517101)) (lf 6715389541134645952528)))) (node (node (node (node (lf 1138823) (lf 105562780467216) (lf 1138823) (lf 1138823)) (node (lf 3020251147) (lf 1130494775464869902) (lf 3020251147) (lf 3020251147)) (node (lf 119310502125765) (lf 9002758786880050085908) (lf 119310502125765) (lf 119310502125765)) (lf 62129856946281)) (node (node (lf 24740957921293) (lf 94568603549726) (lf 24740957921293) (lf 24740957921293)) (node (lf 62125695672337) (lf 1130504672680280102) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002017000365523092) (lf 135252279214136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445872513900345131228)) (node (node (lf 1220629) (lf 131953073193006) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 1130537662458789992) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 8781695104366632828964) (lf 15101304989) (lf 15101304989)) (lf 3391789)) (node (node (lf 10478164998020038606868) (lf 1736788) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575599) (lf 1153029265873731592) (lf 12953575599) (lf 12953575599)) (node (lf 7986864231) (lf 8781695115361749106744) (lf 7986864231) (lf 7986864231)) (lf 3162479))) (node (node (node (lf 10000375941) (lf 9298113855443775946768) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651620) (lf 1130533258775068692) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1925323) (lf 747680004737122326) (lf 1925323) (lf 1925323)) (lf 140753663541484)) (node (node (lf 11611119757) (lf 131951999451166) (lf 11611119757) (lf 11611119757)) (node (lf 1089971177462849682) (lf 138001997414448) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9076798002144061571222) (lf 135253218738246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1157563658807279808)) (node (node (lf 14295408773) (lf 9298059832039456702516) (lf 14295408773) (lf 14295408773)) (node (lf 1564861) (lf 90169080578056) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 1153049059096592422) (lf 14967038111) (lf 14967038111)) (lf 3506497)) (node (node (lf 999903581552459918) (lf 138553498501216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151800) (lf 9003056017858387312648) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 1044943972181082182) (lf 1908841) (lf 1908841)) (lf 3219847))) (node (node (node (lf 4765048839) (lf 94568469331996) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060967) (lf 11141341222) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750363153) (lf 108862657576996) (lf 53331750363153) (lf 53331750363153)) (lf 13724904574675183108148)) (node (node (lf 6420178585566483398790) (lf 7084369473998944649260) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973625493) (lf 1044936279022436408) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622493385) (lf 134155988795496) (lf 123709622493385) (lf 123709622493385)) (lf 3195149)) (node (node (lf 14429708439) (lf 131953610063926) (lf 14429708439) (lf 14429708439)) (node (lf 4362575925) (lf 7969732104954111623176) (lf 4362575925) (lf 4362575925)) (node (lf 876645) (lf 1107994367903711280) (lf 876645) (lf 876645)) (lf 3293515)) (node (node (lf 127005875364007) (lf 1130504670667014152) (lf 127005875364007) (lf 127005875364007)) (node (lf 1468220762355195910) (lf 90169483231246) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1941613) (lf 1071984262045827152) (lf 1941613) (lf 1941613)) (lf 6641530507245635469328))) (node (node (node (lf 13490004103) (lf 105563585773596) (lf 13490004103) (lf 13490004103)) (node (lf 1071961176664227982) (lf 16846274670) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610181) (lf 17181229094) (lf 64327403610181) (lf 64327403610181)) (lf 7986667575)) (node (node (lf 44533509398537) (lf 9298113870836938735660) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424767508503) (lf 1071965573368102982) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728715) (lf 828752495148138532) (lf 1728715) (lf 1728715)) (lf 3391773)) (node (node (lf 14563844233) (lf 117660629778496) (lf 14563844233) (lf 14563844233)) (node (lf 16980091061) (lf 74772159791112) (lf 16980091061) (lf 16980091061)) (node (lf 6778560549) (lf 1108016358136594480) (lf 6778560549) (lf 6778560549)) (lf 3408225)) (node (node (lf 7046897703) (lf 140747891343368) (lf 7046897703) (lf 7046897703)) (node (lf 48933703852103) (lf 8781478919489890746382) (lf 48933703852103) (lf 48933703852103)) (node (lf 16980484269) (lf 1153052362329145452) (lf 16980484269) (lf 16980484269)) (lf 8855211853688846254096)))) (node (node (node (node (lf 872488965) (lf 9298023783451228373008) (lf 872488965) (lf 872488965)) (node (lf 15772000427) (lf 1130512367651176462) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 9003056024455457079316) (lf 128106595147913) (lf 128106595147913)) (lf 62129856913457)) (node (node (lf 95117487743115) (lf 95668115193886) (lf 95117487743115) (lf 95117487743115)) (node (lf 62126769446929) (lf 137999850012710) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106587159) (lf 118760409858116) (lf 48934106587159) (lf 48934106587159)) (lf 9335178535360133824700)) (node (node (lf 46731190509573) (lf 8855401021365870575662) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362543157) (lf 1130538762373087342) (lf 4362543157) (lf 4362543157)) (node (lf 2072797) (lf 828753594659766310) (lf 2072797) (lf 2072797)) (lf 3277107)) (node (node (lf 990878240020267148) (lf 1835104) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819226783) (lf 9076689871766028861448) (lf 12819226783) (lf 12819226783)) (node (lf 6912794663) (lf 8707755023276515573828) (lf 6912794663) (lf 6912794663)) (lf 3342703))) (node (node (node (lf 13221666949) (lf 138548129792016) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 1130494776001740822) (lf 130303739125925) (lf 130303739125925)) (node (lf 13624713357) (lf 1107967979624464406) (lf 13624713357) (lf 13624713357)) (lf 7986896947)) (node (node (lf 17043571204103) (lf 9298113863140357341214) (lf 17043571204103) (lf 17043571204103)) (node (lf 31339638464533) (lf 138004279394352) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 15838576720) (lf 1777753) (lf 1777753)) (lf 3227907)) (node (node (lf 7822230220957683957892) (lf 117659824472116) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056381) (lf 107761266884616) (lf 2056381) (lf 2056381)) (node (lf 12986944728738600517712) (lf 1044936275599491120) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195205)) (node (node (lf 10773348927599370608644) (lf 698136016694919176) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1613893) (lf 78074720927756) (lf 1613893) (lf 1613893)) (node (lf 132506789388489) (lf 140750776565830) (lf 132506789388489) (lf 132506789388489)) (lf 3441021))) (node (node (node (lf 13355786375) (lf 7379508363183486566428) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122169894) (lf 12349300792) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513271052884049936) (lf 129753378816036) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 139104664461525)) (node (node (lf 783713206245908614) (lf 105564659515436) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702322458773) (lf 1130512371275055172) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627905638600) (lf 135255903092846) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3244303)) (node (node (lf 118208171532435) (lf 117659958689846) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 1153011673687425032) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 130849266335792) (lf 1925349) (lf 1925349)) (lf 3391829)) (node (node (lf 126456052433063) (lf 1130512367248523272) (lf 126456052433063) (lf 126456052433063)) (node (lf 127008023060679) (lf 130851414065166) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792429613) (lf 140753326932048) (lf 68726792429613) (lf 68726792429613)) (lf 85771570872336))) (node (node (node (lf 900799099506311300) (lf 9298059818845317169180) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941189365777) (lf 2097307) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762089264516544363790356) (lf 655408) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 135805928259766)) (node (node (lf 79724123619464) (lf 9298239971626505338924) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 138003205521488) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1663131) (lf 1071946878650023972) (lf 1663131) (lf 1663131)) (lf 3522845)) (node (node (lf 118757323341960) (lf 117661166649416) (lf 118757323341960) (lf 118757323341960)) (node (lf 9298023808193998979228) (lf 140746615554056) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15638241445) (lf 7305793459875714990136) (lf 15638241445) (lf 15638241445)) (lf 3195235)) (node (node (lf 7046832165) (lf 85221546786828) (lf 7046832165) (lf 7046832165)) (node (lf 48933166964745) (lf 140747018469390) (lf 48933166964745) (lf 48933166964745)) (lf 7449960495) (lf 95667175669776))))) (node (node (node (node (node (lf 90119) (lf 98965710602256) (lf 90119) (lf 90119)) (node (lf 7046897713) (lf 1044920335097200652) (lf 7046897713) (lf 7046897713)) (node (lf 57730333745221) (lf 107762072190996) (lf 57730333745221) (lf 57730333745221)) (lf 131957436268774)) (node (node (lf 11476787339) (lf 116558702215196) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446959) (lf 891802896575283236) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311307415701) (lf 16375513136) (lf 119311307415701) (lf 119311307415701)) (lf 2056435)) (node (node (lf 9731932296) (lf 100067235512366) (lf 9731932296) (lf 9731932296)) (node (lf 135801968320663) (lf 138005219033168) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321693) (lf 8707691955289546227748) (lf 6510321693) (lf 6510321693)) (lf 3490079)) (node (node (lf 237595) (lf 116561655005256) (lf 237595) (lf 237595)) (node (lf 532543) (lf 9076626821371245559816) (lf 532543) (lf 532543)) (node (lf 16443547813) (lf 9076689898154307928120) (lf 16443547813) (lf 16443547813)) (lf 3424615))) (node (node (node (lf 2483134469) (lf 9298059812248247402512) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416811) (lf 1071941932995690510) (lf 59926672416811) (lf 59926672416811)) (node (lf 1044953874296258756) (lf 118757322850326) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 62129454063665)) (node (node (lf 86321394720901) (lf 105563719991326) (lf 86321394720901) (lf 86321394720901)) (node (lf 11289920813158069854226) (lf 1071947981182058534) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 65426780905495) (lf 17181474884) (lf 65426780905495) (lf 65426780905495)) (lf 141304224555201)) (node (node (lf 12147925139) (lf 100067638165556) (lf 12147925139) (lf 12147925139)) (node (lf 105565532897460) (lf 639585917098639368) (lf 105565532897460) (lf 105565532897460)) (node (lf 794719) (lf 140748628820006) (lf 794719) (lf 794719)) (lf 3391803)) (node (node (lf 10551816850382935736334) (lf 123159530176596) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702576) (lf 1071931485487497224) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257831) (lf 1071964470836330564) (lf 15638257831) (lf 15638257831)) (lf 3309941))) (node (node (node (lf 1543577607) (lf 7895918118056491204636) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674276) (lf 972862741730230294) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 129757137682628) (lf 1107967979624726550) (lf 129757137682628) (lf 129757137682628)) (lf 16309182643)) (node (node (lf 87420906365067) (lf 138549069316126) (lf 87420906365067) (lf 87420906365067)) (node (lf 93091568025198314593337380) (lf 138005219033136) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549291054346960968) (lf 127557845188696) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3416479)) (node (node (lf 47832447049751) (lf 7822284278442500816950) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466539) (lf 129751499767816) (lf 1466539) (lf 1466539)) (node (lf 141302345490649) (lf 107757508788272) (lf 141302345490649) (lf 141302345490649)) (lf 3211591)) (node (node (lf 125355869642884) (lf 16845438984) (lf 125355869642884) (lf 125355869642884)) (node (lf 1459221260487139332) (lf 129751768203276) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 131957033566408) (lf 9076843028238220197958) (lf 131957033566408) (lf 131957033566408)) (lf 3383707))) (node (node (node (lf 13355901063) (lf 7084369465202851627036) (lf 13355901063) (lf 13355901063)) (node (lf 131404458746023) (lf 16845946950) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309199059) (lf 101166210285606) (lf 16309199059) (lf 16309199059)) (lf 1135041812513849524)) (node (node (lf 44531361898509) (lf 109962706092076) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857884217955877012) (lf 108862053679174) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 6789149506826970382372) (lf 1810635) (lf 1810635)) (lf 3277077)) (node (node (lf 10134659209) (lf 116561118134336) (lf 10134659209) (lf 10134659209)) (node (lf 8389107741) (lf 8560036922513145774088) (lf 8389107741) (lf 8389107741)) (node (lf 133056612319460) (lf 1108004263508508720) (lf 133056612319460) (lf 133056612319460)) (lf 3277145)) (node (node (lf 3825524773) (lf 1130531058946473992) (lf 3825524773) (lf 3825524773)) (node (lf 1035945575462789254) (lf 738668407435853838) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906726061) (lf 8781695132953935151192) (lf 15906726061) (lf 15906726061)) (lf 86871082516496)))) (node (node (node (node (lf 1106053) (lf 100065222246416) (lf 1106053) (lf 1106053)) (node (lf 10920940896786177097736) (lf 10403037198) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 48933703852041) (lf 135249863294996) (lf 48933703852041) (lf 48933703852041)) (lf 131957436235950)) (node (node (lf 15944059559947) (lf 138548935098396) (lf 15944059559947) (lf 15944059559947)) (node (lf 7583703085) (lf 140748495478820) (lf 7583703085) (lf 7583703085)) (node (lf 8117540287063797563540) (lf 12348686392) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1711436585126035516)) (node (node (lf 12013707411) (lf 109962840309806) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 1130533264412213352) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 8560181053094384680996) (lf 15101305045) (lf 15101305045)) (lf 3326247)) (node (node (lf 1269907) (lf 138551887888456) (lf 1269907) (lf 1269907)) (node (lf 516143) (lf 8560172030501967134728) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 1098979471933440056) (lf 7986815079) (lf 7986815079)) (lf 3309929))) (node (node (node (lf 9463472261) (lf 1179664) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 1130494775867523092) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044953874296242312) (lf 17181098006) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 141303419363561)) (node (node (lf 11611021453) (lf 7822320294045380313118) (lf 11611021453) (lf 11611021453)) (node (lf 12282388627) (lf 101165472088112) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 129755660517446) (lf 119311441649815) (lf 119311441649815)) (lf 141304157438144)) (node (node (lf 12147990677) (lf 109963242962996) (lf 12147990677) (lf 12147990677)) (node (lf 516139) (lf 8781289765007005958152) (lf 516139) (lf 516139)) (node (lf 778271) (lf 1044926379995037734) (lf 778271) (lf 778271)) (lf 3375425)) (node (node (lf 855771350710796430) (lf 131955757547606) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197728441) (lf 8707836055084459556872) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781959) (lf 9076843027138708570180) (lf 16577781959) (lf 16577781959)) (lf 3342711))) (node (node (node (lf 2617368583) (lf 6715389547731715719196) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 11006148635) (lf 1433647) (lf 1433647)) (node (lf 1062970471896088716) (lf 11006246948) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 68727329300533)) (node (node (lf 96217938927759) (lf 98967589650476) (lf 96217938927759) (lf 96217938927759)) (node (lf 99517816152213) (lf 101165472284728) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509769) (lf 17181638744) (lf 123709622509769) (lf 123709622509769)) (lf 3211529)) (node (node (lf 14429642899) (lf 8855337975369133785142) (lf 14429642899) (lf 14429642899)) (node (lf 2056363) (lf 6125057697579801018376) (lf 2056363) (lf 2056363)) (node (lf 140752589668568) (lf 108857020432432) (lf 140752589668568) (lf 140752589668568)) (lf 3342663)) (node (node (lf 6912598055) (lf 85221278351368) (lf 6912598055) (lf 6912598055)) (node (lf 14295801989) (lf 140746883989516) (lf 14295801989) (lf 14295801989)) (node (lf 16040960235) (lf 1071975465952673872) (lf 16040960235) (lf 16040960235)) (lf 3506559))) (node (node (node (lf 4899086345) (lf 9297978754052024352796) (lf 4899086345) (lf 4899086345)) (node (lf 1071961176664260774) (lf 16846225512) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309182611) (lf 127554489745446) (lf 16309182611) (lf 16309182611)) (lf 7986896983)) (node (node (lf 26939175837705) (lf 1409068) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424767508531) (lf 1044943975603830854) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827019) (lf 8707610890496253411364) (lf 1827019) (lf 1827019)) (lf 3277079)) (node (node (lf 14563860617) (lf 138551351017536) (lf 14563860617) (lf 14563860617)) (node (lf 16980123837) (lf 828737101985349640) (lf 16980123837) (lf 16980123837)) (node (lf 7852630117) (lf 140753058463792) (lf 7852630117) (lf 7852630117)) (lf 3539291)) (node (node (lf 3288653833) (lf 1130537656016338952) (lf 3288653833) (lf 3288653833)) (node (lf 48933166964805) (lf 1071934784022118414) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104396091565) (lf 1153051262549065832) (lf 139104396091565) (lf 139104396091565)) (lf 7084324422609508073488)))) (node (node (node (node (lf 1204359) (lf 7822284257551779889168) (lf 1204359) (lf 1204359)) (node (lf 7181017131) (lf 85221681004558) (lf 7181017131) (lf 7181017131)) (node (lf 128106595147973) (lf 1098959680723877908) (lf 128106595147973) (lf 128106595147973)) (lf 62129856946257)) (node (node (lf 24740957888517) (lf 94568603549726) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362477585) (lf 1130511269750145062) (lf 4362477585) (lf 4362477585)) (node (lf 9003002018649834291348) (lf 17181376568) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 9445872513900345131196)) (node (node (lf 29139004465171) (lf 1425454) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953558581) (lf 1108013062084804712) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810645) (lf 9003056033251550101540) (lf 1810645) (lf 1810645)) (lf 3440941)) (node (node (lf 10478164998020038606860) (lf 138552693194836) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575583) (lf 891787498379329544) (lf 12953575583) (lf 12953575583)) (node (lf 7449927751) (lf 1153049060304551992) (lf 7449927751) (lf 7449927751)) (lf 3211631))) (node (node (node (lf 11074117765) (lf 117657408552976) (lf 11074117765) (lf 11074117765)) (node (lf 90673421184014633310388236) (lf 16845553686) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1663115) (lf 828744798566744086) (lf 1663115) (lf 1663115)) (lf 140753663541480)) (node (node (lf 6346382602072256233604) (lf 1294366) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1482805) (lf 16844980272) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 17181491270) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162371)) (node (node (lf 14295670933) (lf 117659824472116) (lf 14295670933) (lf 14295670933)) (node (lf 1548467) (lf 91268592222216) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 882806686598234160) (lf 1843297) (lf 1843297)) (lf 3522881)) (node (node (lf 8191210140077751713934) (lf 138554572243056) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441922748) (lf 9076842994153359736840) (lf 140750441922748) (lf 140750441922748)) (node (lf 7584161865) (lf 1062958370958999622) (lf 7584161865) (lf 7584161865)) (lf 3375485))) (node (node (node (lf 9597689991) (lf 9297933718055750565916) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060943) (lf 16845684774) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843385361) (lf 11006509092) (lf 62127843385361) (lf 62127843385361)) (lf 13724936101521842143284)) (node (node (lf 711647915559436422) (lf 100067101294636) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702591025317) (lf 1130531062167699512) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101272277) (lf 135255500439656) (lf 15101272277) (lf 15101272277)) (lf 3244301)) (node (node (lf 12282159239) (lf 1490998) (lf 12282159239) (lf 12282159239)) (node (lf 4362575917) (lf 8560027915313891016712) (lf 4362575917) (lf 4362575917)) (node (lf 942181) (lf 118753162035248) (lf 942181) (lf 942181)) (lf 3178833)) (node (node (lf 127005338427527) (lf 882790748243132424) (lf 127005338427527) (lf 127005338427527)) (node (lf 1468229558448218118) (lf 91268994875406) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 68727060930667) (lf 1108013059601662032) (lf 68727060930667) (lf 68727060930667)) (lf 6715317483540607893520))) (node (node (node (lf 9731907717) (lf 9298023790048298139676) (lf 9731907717) (lf 9731907717)) (node (lf 8781505959233624260750) (lf 16375832692) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 12348489776) (lf 48933972254741) (lf 48933972254741)) (lf 13798700558169410289718)) (node (node (lf 10035244958226898321416) (lf 117659287601196) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 65424633258007) (lf 1130534361642156102) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056403) (lf 891802890870849572) (lf 2056403) (lf 2056403)) (lf 3440925)) (node (node (lf 14564139157) (lf 131954281152576) (lf 14564139157) (lf 14564139157)) (node (lf 12684992669) (lf 972852292208689160) (lf 12684992669) (lf 12684992669)) (node (lf 15906709733) (lf 140753461166128) (lf 15906709733) (lf 15906709733)) (lf 3490145)) (node (node (lf 7046750217) (lf 10403020812) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874311) (lf 891790796914212878) (lf 57729796874311) (lf 57729796874311)) (lf 9298240007368016167084) (lf 94567664025616)))) (node (node (node (node (lf 1409359877) (lf 109960827043856) (lf 1409359877) (lf 1409359877)) (node (lf 11745452171) (lf 137998239399950) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906181) (lf 90170020102166) (lf 128107668906181) (lf 128107668906181)) (lf 62129856716849)) (node (node (lf 9731940491) (lf 98966650126366) (lf 9731940491) (lf 9731940491)) (node (lf 1466419) (lf 1130522264866586662) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 127556503011396) (lf 65426915254343) (lf 65426915254343)) (lf 210014640521278)) (node (node (lf 46732801187861) (lf 117659421818926) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288719541) (lf 76974940848136) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810589) (lf 972868784883105830) (lf 1810589) (lf 1810589)) (lf 3375413)) (node (node (lf 990895282651873428) (lf 1966192) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581121) (lf 1153030365385375752) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118569510) (lf 1153030369411907652) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3375473))) (node (node (node (lf 13221798021) (lf 6715326497336932417564) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 85222217875478) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906611397) (lf 7231952421693516349462) (lf 15906611397) (lf 15906611397)) (lf 16577896691)) (node (node (lf 25840603766799) (lf 117658348077086) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864357) (lf 138004547862576) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348821) (lf 15972810832) (lf 53332287348821) (lf 53332287348821)) (lf 3260675)) (node (node (lf 1237015) (lf 123157382692916) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 108860778528776) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348696) (lf 1062950674377408560) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227973)) (node (node (lf 99517413499013) (lf 1130481580922486792) (lf 99517413499013) (lf 99517413499013)) (node (lf 1459221260487163973) (lf 1152999579327774732) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 1080992019110461640) (lf 8560262136579375169606) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473789))) (node (node (node (lf 10134610055) (lf 98966515908636) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122169870) (lf 16845832248) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513271053890756624) (lf 134151425392676) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 139104664461493)) (node (node (lf 783713206178758790) (lf 8855301941074556616748) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 107762542051396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778333) (lf 17181818990) (lf 778333) (lf 778333)) (lf 3326223)) (node (node (lf 100615985488007) (lf 123157516910646) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074909) (lf 747672308155727880) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 134148203872304) (lf 1990885) (lf 1990885)) (lf 3424597)) (node (node (lf 126455515504774) (lf 85221278613512) (lf 126455515504774) (lf 126455515504774)) (node (lf 118210990497927) (lf 134149948997646) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429734148749317144620) (lf 1108016358136594512) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 6346391609265000529936))) (node (node (node (lf 1138699) (lf 116558702215196) (lf 1138699) (lf 1138699)) (node (lf 62125695688749) (lf 2097403) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726248130400632852) (lf 14496235568) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 135805928128694)) (node (node (lf 79724123619464) (lf 138550008840236) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107957927) (lf 138004279394384) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956932425629850) (lf 1098968476816900132) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359007)) (node (node (lf 118759605059732) (lf 131954818023496) (lf 118759605059732) (lf 118759605059732)) (node (lf 1564735) (lf 7231952413996934955016) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 882806687403638840) (lf 16443613413) (lf 16443613413)) (lf 3228003)) (node (node (lf 3825508361) (lf 137998104920076) (lf 3825508361) (lf 3825508361)) (node (lf 57729259986953) (lf 8781695092272004923406) (lf 57729259986953) (lf 57729259986953)) (lf 7449927727) (lf 8855220860888101011472))))) (node (node (node (node (node (lf 155655) (lf 7084369458605781860368) (lf 155655) (lf 155655)) (node (lf 7046832137) (lf 1130538755796418572) (lf 7046832137) (lf 7046832137)) (node (lf 48933166948361) (lf 118757188632596) (lf 48933166948361) (lf 48933166948361)) (lf 1080995317913796782)) (node (node (lf 13624270987) (lf 9298113862040845713436) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688721) (lf 1130512369127571492) (lf 62125695688721) (lf 62125695688721)) (node (lf 134705007206597) (lf 16509747248) (lf 134705007206597) (lf 134705007206597)) (lf 2056427)) (node (node (lf 1543675923) (lf 105564793733166) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1130531064315183192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369941) (lf 1153022670682914852) (lf 8389369941) (lf 8389369941)) (lf 3522847)) (node (node (lf 253979) (lf 117661166649416) (lf 253979) (lf 253979)) (node (lf 4228309023) (lf 1153022668803866632) (lf 4228309023) (lf 4228309023)) (node (lf 15369543845) (lf 1044936275599687736) (lf 15369543845) (lf 15369543845)) (lf 3178857))) (node (node (node (lf 4630618117) (lf 116557896908816) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964941) (lf 1130534357884059662) (lf 59926403964941) (lf 59926403964941)) (node (lf 972888033719779464) (lf 127553416003606) (lf 972888033719779464) (lf 972888033719779464)) (lf 13577312605488510795824)) (node (node (lf 95117487743109) (lf 105563719991326) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282405043) (lf 1130534359494672422) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 13288210502) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141303419248833)) (node (node (lf 14295408787) (lf 100067638165556) (lf 14295408787) (lf 14295408787)) (node (lf 516157) (lf 7305550239107557474312) (lf 516157) (lf 516157)) (node (lf 6510338079) (lf 7231952430489609371686) (lf 6510338079) (lf 6510338079)) (lf 3506491)) (node (node (lf 10551960982613777399830) (lf 131955623329876) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047669808) (lf 1107960283043332104) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16577847527) (lf 1107993268392165444) (lf 16577847527) (lf 16577847527)) (lf 3211639))) (node (node (node (lf 2617319431) (lf 86871887822876) (lf 2617319431) (lf 2617319431)) (node (lf 1062944631225090188) (lf 1044920335768289302) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 120959836651660) (lf 8560262110191096102934) (lf 120959836651660) (lf 120959836651660)) (lf 9224480056519836713138)) (node (node (lf 96216999387275) (lf 7084333445201925619756) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593337364) (lf 17181138992) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622509781) (lf 130856380121176) (lf 123709622509781) (lf 123709622509781)) (lf 3514795)) (node (node (lf 10256777044238822162438) (lf 105565330604086) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466523) (lf 134149546344456) (lf 1466523) (lf 1466523)) (node (lf 123709958095064) (lf 972885277557686320) (lf 123709958095064) (lf 123709958095064)) (lf 3227975)) (node (node (lf 125356406513796) (lf 738675560167014408) (lf 125356406513796) (lf 125356406513796)) (node (lf 14295834821) (lf 134149814779916) (lf 14295834821) (lf 14295834821)) (node (lf 7449976939) (lf 1153049061244076102) (lf 7449976939) (lf 7449976939)) (lf 3408255))) (node (node (node (lf 13356032135) (lf 100066027552796) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 1269840) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 107763280150566) (lf 14295916691) (lf 14295916691)) (lf 1103514964915290292)) (node (node (lf 26939175854089) (lf 116559775957036) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857885867424645268) (lf 138001997496390) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056413) (lf 7305658340891777351716) (lf 2056413) (lf 2056413)) (lf 3293461)) (node (node (lf 12416376981) (lf 123158187999296) (lf 12416376981) (lf 12416376981)) (node (lf 12953559221) (lf 8707610875103090622472) (lf 12953559221) (lf 12953559221)) (node (lf 7315726437) (lf 1062977062656868400) (lf 7315726437) (lf 7315726437)) (lf 3359067)) (node (node (lf 2617548809) (lf 1130533257969762312) (lf 2617548809) (lf 2617548809)) (node (lf 126458200121478) (lf 8781388847497343172622) (lf 126458200121478) (lf 126458200121478)) (node (lf 16175177957) (lf 9076843038133824847960) (lf 16175177957) (lf 16175177957)) (lf 9297870661063897497616)))) (node (node (node (node (lf 1138821) (lf 9297978747454954586128) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 16845488142) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 17181081620) (lf 57729796874249) (lf 57729796874249)) (lf 131407344877742)) (node (node (lf 24740957888523) (lf 6420241643651337650206) (lf 24740957888523) (lf 24740957888523)) (node (lf 35737416605713) (lf 91269867372582) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834406036) (lf 127555697705016) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141304224719085)) (node (node (lf 14161207443) (lf 116559910174766) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1071984265065775208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843421) (lf 8560262117887677497380) (lf 1843421) (lf 1843421)) (lf 3408169)) (node (node (lf 1269899) (lf 117661971955796) (lf 1269899) (lf 1269899)) (node (lf 516127) (lf 8707745983091911983112) (lf 516127) (lf 516127)) (node (lf 7047274567) (lf 1107986671322398776) (lf 7047274567) (lf 7047274567)) (lf 3244397))) (node (node (node (lf 11074084997) (lf 138548129792016) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 137998641790996) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 6789140491931134230550) (lf 1663051) (lf 1663051)) (lf 141303419347177)) (node (node (lf 10537246853) (lf 109961766567966) (lf 10537246853) (lf 10537246853)) (node (lf 16308953267) (lf 138001057775664) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571270) (lf 130855172161606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1157563658807279808)) (node (node (lf 14295474325) (lf 8855337974269622157364) (lf 14295474325) (lf 14295474325)) (node (lf 417835) (lf 82472499068936) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 8707908129171172032550) (lf 15101321431) (lf 15101321431)) (lf 3408193)) (node (node (lf 999886538786652302) (lf 138552827412566) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115624304824) (lf 8781623031379431981064) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781927) (lf 1153049061109858372) (lf 16577781927) (lf 16577781927)) (lf 3449251))) (node (node (node (lf 4764852231) (lf 94568469331996) (lf 4764852231) (lf 4764852231)) (node (lf 26941189349415) (lf 11007123492) (lf 26941189349415) (lf 26941189349415)) (node (lf 129757137633420) (lf 101166076067876) (lf 129757137633420) (lf 129757137633420)) (lf 68727329169461)) (node (node (lf 96217938911371) (lf 98967589650476) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447589) (lf 138001057972280) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272279) (lf 129757942218856) (lf 15101272279) (lf 15101272279)) (lf 3326217)) (node (node (lf 10671546503) (lf 109963377180726) (lf 10671546503) (lf 10671546503)) (node (lf 2056347) (lf 738665108900970504) (lf 2056347) (lf 2056347)) (node (lf 140752589652184) (lf 972886377069330480) (lf 140752589652184) (lf 140752589652184)) (lf 3195211)) (node (node (lf 10847144912193109417990) (lf 137997836484616) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026937276696404100) (lf 8707691942095406694412) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906726091) (lf 1108004263508508752) (lf 15906726091) (lf 15906726091)) (lf 3539327))) (node (node (node (lf 9740205138888510980100) (lf 105563585773596) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1071952929991475342) (lf 15838961772) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1089988771796639890) (lf 130853024677926) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 7986798679)) (node (node (lf 44531361882121) (lf 138550008840236) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772698647) (lf 1130531063107223622) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056415) (lf 9002758795676143108132) (lf 2056415) (lf 2056415)) (lf 3326231)) (node (node (lf 14564139159) (lf 116561118134336) (lf 14564139159) (lf 14564139159)) (node (lf 12685058221) (lf 882780298319101960) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 1071986461069115440) (lf 7315693637) (lf 7315693637)) (lf 3318163)) (node (node (lf 7046832167) (lf 1107970729612066824) (lf 7046832167) (lf 7046832167)) (node (lf 57729259987013) (lf 1098956382188994574) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175177901) (lf 1153052362060709992) (lf 16175177901) (lf 16175177901)) (lf 94567664025616)))) (node (node (node (node (lf 1204363) (lf 8855301925681393827856) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 1130504671069667342) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 828743700665794580) (lf 110514274869385) (lf 110514274869385)) (lf 62129856946225)) (node (node (lf 9887652990688889487364) (lf 7084333437505344225310) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583834161) (lf 1130512369261789222) (lf 7583834161) (lf 7583834161)) (node (lf 1761367) (lf 108864805060676) (lf 1761367) (lf 1761367)) (lf 9445872513900345000124)) (node (node (lf 46731190509587) (lf 138550143057966) (lf 46731190509587) (lf 46731190509587)) (node (lf 3825655861) (lf 1130538761970434152) (lf 3825655861) (lf 3825655861)) (node (lf 16980353237) (lf 1153049058962374692) (lf 16980353237) (lf 16980353237)) (lf 3457325)) (node (node (lf 85837127663780156267462668) (lf 131955757547606) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 7969885227341442498568) (lf 12819292335) (lf 12819292335)) (node (lf 7449927719) (lf 8781713129760258621496) (lf 7449927719) (lf 7449927719)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 123154966773776) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307602444) (lf 738675561106538518) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15772246155) (lf 882787994900496406) (lf 15772246155) (lf 15772246155)) (lf 140753663525096)) (node (node (lf 1171471) (lf 138549069316126) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 138003205521456) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061472918) (lf 14496235600) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195139)) (node (node (lf 117110136348821) (lf 1474612) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548459) (lf 9127198728) (lf 1548459) (lf 1548459)) (node (lf 53332690018385) (lf 891813885987192880) (lf 53332690018385) (lf 53332690018385)) (lf 3547567)) (node (node (lf 1351717) (lf 698134917183275016) (lf 1351717) (lf 1351717)) (node (lf 140750441922744) (lf 1153049057083326472) (lf 140750441922744) (lf 140750441922744)) (node (lf 13282160193960349040712) (lf 1071965570347958342) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391869))) (node (node (node (lf 10134560903) (lf 8855220867485170778140) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 1269808) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192721) (lf 118758262374436) (lf 62128917192721) (lf 62128917192721)) (lf 139104664576213)) (node (node (lf 783705509597364358) (lf 100067101294636) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702591025301) (lf 1130534360702631992) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564368585) (lf 17181769832) (lf 14564368585) (lf 14564368585)) (lf 3162383)) (node (node (lf 14429642887) (lf 116560447045686) (lf 14429642887) (lf 14429642887)) (node (lf 4362575901) (lf 8707601867903835865096) (lf 4362575901) (lf 4362575901)) (node (lf 1594336947366314084) (lf 127550328799280) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3211601)) (node (node (lf 127005875298439) (lf 1130511267736879112) (lf 127005875298439) (lf 127005875298439)) (node (lf 12027736550504451858438) (lf 9529851918) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 68727060930661) (lf 140753058463824) (lf 68727060930661) (lf 68727060930661)) (lf 85771570872336))) (node (node (node (lf 13490004101) (lf 109961632350236) (lf 13490004101) (lf 13490004101)) (node (lf 3288719405) (lf 16510050422) (lf 3288719405) (lf 3288719405)) (node (lf 64327403610133) (lf 13153894448) (lf 64327403610133) (lf 64327403610133)) (lf 135805995245751)) (node (node (lf 10035389090457605734408) (lf 123156845821996) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 65424633159703) (lf 1107994370387132486) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728667) (lf 972867685371478052) (lf 1728667) (lf 1728667)) (lf 3473693)) (node (node (lf 14564139145) (lf 9298239982621621616704) (lf 14564139145) (lf 14564139145)) (node (lf 16980091053) (lf 1044909887320358920) (lf 16980091053) (lf 16980091053)) (node (lf 16443580645) (lf 140753863868464) (lf 16443580645) (lf 16443580645)) (lf 3514795)) (node (node (lf 3825606693) (lf 738675560435449868) (lf 3825606693) (lf 3825606693)) (node (lf 44535120453641) (lf 972855590743834638) (lf 44535120453641) (lf 44535120453641)) (lf 1957999) (lf 9297933711458680799248)))) (node (node (node (node (lf 2483101701) (lf 7896107262643771342864) (lf 2483101701) (lf 2483101701)) (node (lf 15772016811) (lf 972862741193359374) (lf 15772016811) (lf 15772016811)) (node (lf 119310502109321) (lf 10066722838) (lf 119310502109321) (lf 119310502109321)) (lf 62129722695761)) (node (node (lf 95118293049483) (lf 98966650126366) (lf 95118293049483) (lf 95118293049483)) (node (lf 3691421747) (lf 1044926383417786406) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 129755526299716) (lf 48934106488855) (lf 48934106488855)) (lf 210014103650366)) (node (node (lf 10182981046450943836164) (lf 123156980039726) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639157) (lf 78074452492296) (lf 12416639157) (lf 12416639157)) (node (lf 16980353181) (lf 1044926379994775590) (lf 16980353181) (lf 16980353181)) (lf 3424565)) (node (node (lf 990895282651873420) (lf 2064508) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806208975238779568176) (lf 972852292208951304) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040927463) (lf 972885277557784644) (lf 16040927463) (lf 16040927463)) (lf 3408241))) (node (node (node (lf 7231862348606289805445) (lf 7084261378811794538524) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304812884133) (lf 137998776008726) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832672909) (lf 891795194960723990) (lf 14832672909) (lf 14832672909)) (lf 16443662515)) (node (node (lf 25840603750411) (lf 123155906297886) (lf 25840603750411) (lf 25840603750411)) (node (lf 64325255864341) (lf 130852286480432) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348809) (lf 16375513168) (lf 53332287348809) (lf 53332287348809)) (lf 3293443)) (node (node (lf 30238650327059) (lf 131953475846196) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564843) (lf 9127460872) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348688) (lf 1071957873766367280) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260741)) (node (node (lf 125906229502117) (lf 698140414741495816) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459212463588810756) (lf 90169349013516) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 131957033582820) (lf 8781623065464292442182) (lf 131957033582820) (lf 131957033582820)) (lf 3506557))) (node (node (node (lf 11208351879) (lf 8855247889082935050268) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 13154607172) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 135250937036836) (lf 1728595) (lf 1728595)) (lf 139104664330421)) (node (node (lf 1187857) (lf 105564659515436) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759972) (lf 138001863278660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765570287955020955674) (lf 135256305746036) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3457297)) (node (node (lf 118208171532423) (lf 131953610063926) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107765) (lf 6789149491433807593480) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 135247849717808) (lf 1925351) (lf 1925351)) (lf 3490135)) (node (node (lf 126456052375686) (lf 137997836746760) (lf 126456052375686) (lf 126456052375686)) (node (lf 126458200129735) (lf 135249460641806) (lf 126458200129735) (lf 126458200129735)) (node (lf 16175177963) (lf 140753461166160) (lf 16175177963) (lf 16175177963)) (lf 7084261372214724771856))) (node (node (node (lf 1006739467) (lf 131951865233436) (lf 1006739467) (lf 1006739467)) (node (lf 4362477615) (lf 747687708499165220) (lf 4362477615) (lf 4362477615)) (node (lf 119311307530437) (lf 15570108464) (lf 119311307530437) (lf 119311307530437)) (lf 1112522164304265398)) (node (node (lf 79724123619464) (lf 98967723868206) (lf 79724123619464) (lf 79724123619464)) (node (lf 105015777091751) (lf 130852286480464) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810525) (lf 140748494602276) (lf 1810525) (lf 1810525)) (lf 3408159)) (node (node (lf 972878684649324680) (lf 1638472) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362592311) (lf 7305739390291907379208) (lf 4362592311) (lf 4362592311)) (node (lf 15906676933) (lf 9002893914660080746552) (lf 15906676933) (lf 15906676933)) (lf 3260771)) (node (node (lf 7046897701) (lf 882790748511567884) (lf 7046897701) (lf 7046897701)) (node (lf 48933703852101) (lf 6051207677487115059220) (lf 48933703852101) (lf 48933703852101)) (lf 13503521126143666995246) (lf 95667175669776))))))
set_option maxRecDepth 524288 in
private def p25272 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ba2799c0671cc13cc624f83d686030c0472b4f2f80c20f9a77fc5af1dfd3cb608381468ef717fc2ab87950f661dea795c515091d002600480c29e53168c793c05b07c53a062928e808f4f164c2e386751e0e1e9a36bc7b10dad3c96116856f1e153bd62bc84851de91c8e3e2872306613c062d18f009e47041c23a802902413c8631e86788ec316541ea47438e861ec43b084c2892b168c20d83e28923124427184949e3f15dc31687089e3b030c36d87469e3714640cd4f198aee3c5e2d085be9e2b0cdc1354f1387220c1c19a83ae9e231694787c4211e053c360148475020e0f0c0a387390dd71ec43754f0b8b8e1772385c70b0e953c2621f843b09f93c062bc8f008f5b1cac3d64f078f661dec2ab4f058b461054781c5790b811e663a585ff0ede1e62780c4150b793bfe18181de9dfb18ac7394efb8de61bfa77cc21f06a13bd601d8ef49def16943604ef5883a0f3a779c599093a0f5a385c76f0e153bc62768444896f105c74c44b5896a13ac25b4e7180ce39c2777c4cb1ddb118c2594eeb8c7a160c2b24ee988ea0f0a241c58309063a6a773c599094a0f5a772c5ad061f016c1f2430d861a0cf41874ee38aee170236dc7a90db51bb63cb86ec85cf01841f142e385ce0cd41714ee18a1a3b7e29785469caf019c72b4edd82a614cc2594edb825e14642474ed989560f7a76bc35906a60d544684ed59daa3b5c62c81fd191d3b5e1008209189d3b565a18b3903fe2cca607cce118c20b046074ed3806a0702768c3830a4e3a22334c64f11091996334855d0cc93b3e28886a10a951c5e3d087169d9b1aac2a64ecb8b0e0722764c08301693b1e31e86629d8b18f42c186629d870e5c18346078ab6181a6c4cd871b16184c6c44e0f9c1e0972760c08301ad356e04180d28d031a0c356467d8cfa15843404d599ab2356c3098d568a9f0e4c732454d8a9e13842a64ebf8f9e1ca619887370e513af617d87c90e431ebc390419f8312067a75dc5310a8d1e8e3a287b30f453ae604180d49d6f086400c4eb587260eba759c59b07a93ac602983d69d5f0a9c1a84ead8b561592237c10f095211ba755c5ab1d5301640ee4ea781e22f1a752ce970ea93a8e3a187b10d953a8600a801701a93a7e20783f513b53a7610b826a8ebb1ebc3ae4e9b883e3a6601883ce8c831594342864109f91c262cf85be83771c240dd47b787020e82362c7b70d8a1dcc29e4e978f621d0a74ace951d2e31b40f18c589d2f07ec0f78c4a9d2b313463f81e918c53a4e27484fb088d021610b808501a53a4674880f101c62f62748cbbb01d62f0a34bc65f0d2d3a3e0a98533036918361cc860c9d133a2429e4e8d8a2a0f1c2234e518702394232dc65b0cae1592745c53f1d130e94743c7750eee1cca0d8c18b03613a160c2853d08ee064a34cc51b0d313a0e34186970d3218f42be8564877300bc2c282d5038d0ede1dc8333076d1ae62358015096612c42d683e28d6f002c35c86b69d0314fc73fc69f0dcf38043b846c18602077a243c6c10dcd1206240848709f939f62d281de9cf715dc2df4e79855e0d4273bc515089539461ac83a4944f00f400c46e3882a1ba2003c00700021b8a3c9c7b10f2528965138a2509f91d063b787408dc7048437184c28dd3168c1f146c38d861ba2044c18f01111d963cb87648dfb394437e47078b5216c413646c98e0e14fc36487789cd739ac37e4e758bee09c2739c5cd0c0939c62d883e29cdf16bc0ef46f98a261be2736c375033939ae3e287709cd3049c09980189ccf158c3314e65842e09c20cec5190339398e28a848c9ca7394c29f4e618b620f9a727c1891c9d397e2d881e09cbb1cf436ac7a90da9396e1b683b49c9b062472646e58f2e1b923c7c7a90f1d1d8e28784468dc71d8c3714e598d061a6239dc7b30e75395e2d881de9cab1bcc3b947138f721c4a729ce090ee539463e287b48ebf1ddc3af4e438312390a727c51d1c9b0dac0cf47098e821dbc3844e4b86d238c23b1c7b30ec537de28e8df69c93054c0c04e438a3e390a723c73b0f661e22722c18b031e0352721c379033d1e762e685f48c4f1e743134e418e3e1ebc3dd4e3f842e09b22e2c5590cf5170e2e185590b8938f62b085630c0938ee2ac855b0c0938e61d487be8f87022c2e98e308f3f169c33d46298f6e1764362879f0c511e763e187c50f39388e1b08e229c6f38043da4e3586d20eba6fec3231bf938ce188834504e938c610b82489c5f1a0c1bb85f30d3538b602a807b001e0352715ce1b074538a639786f38f721bca253c461094d389e14d83a49c4b044c324848e9c47142c2ec868c9c430a9c70fc21706de0d4270ec1850a16064a70dce090e5d38661b8812d074d385e1b782489c2b142c3454e13826a060a306c18b02a206c2305c583079d036e305855f0c19036606c801301b538463e783a10e6b1b2439a4e0f8d3e1f2c38cc7a10e31383608580188367062c0d94e0b88c6123a704c7b90f6d381e3968e058f8a1bf2701c7cd0e0b1ddc3824e018f8a1f0a6ffc3af066a0c226fec367075d37ee1d28df98f861f143964df7831202cc37cc375033d1b1e1c08357030a09e41d280930e6606541d4c6c70df106760c4812f03390e9e0c4819c864f0ea419383a69beb061428283570325150e0c385270706069a2a0c433088913762a184dd0a81) (q (ReplayFast.packedGroup 6 0x3c727a4c57b03893cc6286848d1e4713ac2a3423d847a07021ebc49f07e60f5a78ec5a50af63c3e0ef81dd038e09940e24efd8b0e071a774c369075e3a9619f82489cc3161c0e247378ad61cda72ec02f0381391e02d841b00f533ee02d849499cf04b41b8844f8a3a0e9a224c44909ca113a60ec835106e300625e883097a717bc31841e184ce16ac0f0477f84ce1dfa3dcc0511e6101360268bd28f5f0c841d7478b804e15423b5c53d0e4e1dca2a8c45b0eae1d5439d8e970aa11d96027876104aa3c723a4c6250c3233ea36dc2a705b919d62d781dc8b33087c2b245538aa6116a29bc1110031013629b804f18aa01343dc86750db63cf41f48c5718be108c20f859918b231441ea856b1d2e1e1c3c585b68db719d43dc8c4f18ae108c7878c588ceb19d47748c548ceb1ee4026853707a212ec3b283bb084a01642d281df05d2077412684bb07a20fa433a8c5f060a33cc03c88348ceb013c2cc8ef3093a1d143a387490e761b6c3b580c30cea000c2aa83c08ecb1d943dc8c51084231623b2c5370eca013479e8c5f093a26623c5c62518991d966268205189d154e2c587550eb21e4c3c585ff0aa616da29bc53718a51cde39b8e470b6d14de02680591cc101360268bd2898b15bc03f8027045a025c72e83c08987167c77e404d989601343dc83e91d661d243b2853702ee05ac0b884c50842315c1f48c51183a127c2618c00898b05dc1e884c51d4914de62681eb189d01363dc8c4b009a108c20c81770f5d01363dc8ce7009a106c629404d9d4a3d2402685369d4b33dc0f78d0e99cf1e0420d8ce6898711d426144599d663a9422c4a4d8aea16fa39fc337033d13160b584c48dcb15a42db44c5897633cc4cc411f8ace187c2db404d8f7205ac0b88c59009a0fa462a84c5011630745268c0100521cdc23a81070e721cfc35a86e50eca020408f44c587d230745df84c5180114de3dc841718a11316014807f1ec1047e791811f098a130c1ae8505032a14dc24d87510de13d8608384750d6a1ce41df4f5f8b520f9a7adc50d09193d4e28784448ae304a408843c38ae20f0a7a6c33306211aee35d80c29dd303ac6264c2f89da152a496c5a10b811ee65e98c2f02ee05cc7a887b91e9a3ba42d28ee305c6300462e892d057e313a774cee9189d3d36629804f18aa3164626858f01d618947a64f2586d60e9a787c205189930be7a887b9185d33ce7a98c528f7331543dc8f5a97ff24440a28900924b016403d47c58b423c823dccc551ea21f140b987b88f8b3c94679817709060b8c3e28f1117fe30046278c4b18ba0bbc15f8925061a16847874bff85c62ffc49b4e33855a0442679cf511c651e063c08d0319ca07bc6794f5d8a3a066a7adcf5118a60fac62846bb8db61aea7acc5151eaf12342798446986313b42a34c2f9e4a30746298c57093e25ea5ffcbff185e0afc6184f558a6206ba7a9cc57093e3072244c4890c153d4602d83e09d0b016c3ba4e338f7231523e2cc551d0a016c3e24a87886a0222542ca85150e13f2680c3971c6533d64508317113d15461e0855107a9339e6738d0103d633d27a7c4ed088d1ebe3d78d009e93343467381ef19e93c967928f489e9b0f547a5c7470eb2116a7a4c16b189d3a167428c549a27189430e8d129e4b05b462a805707c2315c3dc8c5312f6127462f83051dd3312c0f58c4c9d0b0f843e2cc5907ea314a3dccc5707e6314a3d9c7a10b851ec631685c28f5f33d41028d0c8f57026400c47a99c7a39ba3d0c6a7076d1e5e3e38e091c451e1629881b28f07144c0cd47818f0233e40f58cea8f0307cc1028ce28eff16ac0ee477d8dca002a3bbc5b107c91dd62d183e48edf1414742476d8c2e3c9234bc6830d2d064e0c28192834b061c0d241a9830e06a20cac1850329065e0c281968357061c0d541a7830e069a39bc4051dd11bee39b86fa8e9f1ddc3a7472b8eee1dd236ec72b0db91b3e39586ce8e371dbc38d46bf8ede1afa3a5c76f0e951c463d087108dbf1e8436f459d8f5e167238fc7af0e3d1c9e3dc87268d7b1ee435e47518f8a1d42152c79705491dae3cb87aa88631ea421847598f521d62392c7b30e491b4e3d986d28d6b1ec435a459d8f0a16722abc7830aad1da63c085568ecf1dfc2ab47538efa155a26fc76d09bd1d463b384de8e9f1dac26f47278ed2137a218c75108611c963a784308e371d4c21843318e4e0cc235ec72506610a9638d82a480171af400546bb8d76002a35ac6b500151afe35f800a8ac7158c2fa4f1b83123c6a7a3c5a907bd1d8602787609e8b144c75d4ee1898e3b82759c0531d653a3e0c58e8e8d331a0c34c4e35872638d237cc1890df104460c681108c8f1a143234199831206620cdc189033506860c481a08ba31a1c2e846958d061a52349c6830d2506be0c581ae836b062c0da41ad831606b234dc6830d3538561b28e14860b018c1824ef780c63bda72fc0671cbd38be28d8e2e9e87052400c424b8aa617fa123c247066e092a7a0c41707c53cfe02d83e69dd300a47744f3b80b63aae2d483e29c4310642558ee484cb0e5c710426180b23aac2d5826104ca3cea79ec0591dfd1c36395870c9e77077c17ec2fd06a139be2d386788f5b021c06b46ef8cea1eb43774305860a39ba79cc3031e6f16bc0ed4ed98b5a3b6279ac7730eb71ee43ad4ee98ad6) (ReplayFast.packedGroup 6 0x277450185bd15fe007c1368a9901ba094c010c0ff0ff5007e12589dd0dc62b9400f8a57140641f483b8049031a063c0fc820318aa2b345138ef71dfe2b745218b0307e20c0200fc18d031e007c51380208497418452b907d0dc641dc0c6818f0aa226dc31589c7144e2754261824a800b0fac013845b0f161d5c002906e849727641f5802701e2063c0c589e90c3a165483a8a3713761d5c3aa80dd0e761e4c126824b078118ae52b8551136e1b8c4ec907d20ee0d2c19c84f109ee06dc114824303ee418c4e88ef71dfe26fc25c89ef094a23a22deca5720c241f483b85750b79154652b86e309f6063427884e909ee063c2a883f708062b6451381f91509154652b8a0320c241f437190770aea06340c7862b140201240f681f913f227dc5138817004227fc30885508c57295c0fc801b14ae280c83e86e320ee13ec27884e909ee41e4542804904061b443154a378c3a116a315c4fb09e213a427b8a851506012453f8ef71dfe28dc7738a8a8b7b18ac2de8e9294ff3acc53f45bd8b3e06340c78019079216f283bc9e309f60634274818f03f241dc54446e3a0fa29ac27d84e90dc6111a569c20315a5008600d802113fd205e2d285be8ffb1ff43f987ed04fa205a3f9c279050a1fca3fec7e921021ff2733ce670be9420614887f8803f007c00d89f6a0ff295c10381fb138d41f652b8207138541ee26583e4a0f313ec0c684e9031e41de5138446940703cc0768a02a0eb01fc0718764947b173475643018da23b9a023c049008e01145588a8f060228f2839c257151d025e03f80e3012d298e53183ef14d541c63108a6aa0df1b4c04b47418e821e42836c527206541ae2d281dc944b289412a82511549289627d84f109d213dc5088253144941a60c6818f0031419e1ab906587060e8a831d06303c607e44e4506394fe07b44e3506189f613a422547418e820f0234bc51706e61a5a3a1c49d0e863bca82fc2d50385417626088228bbf177c2f38564a0b7140c715868ca0b3390c0198cec82bf056c0af801887b717ac28d846309920f1c1ed848b0a82196a82bc525030a141439350558cb219742b25053873214cc0b081b0a0a315842ac8666a09f10b421385a307cd41362829030a0970e640a881aca09314cc0a981aea08f14cc0a981b082bb0e640ae81aca08b14148188e559caa14f2821c5052062410672a853e87b716e41ed8424a07f160c24483cf015e068281ec4f309da12ca819c1a9046f39ac29e4235846e0cac11a503186c2024c0ca4d1187d6100c5bf4ced8a3e40c25abcb571a2207d467642c99c820b22139c51f206509be139833f04dd3c6e0978f1aa0330dc480c4d778cca35da81dc0b7035540e6097848ca06f02dc07e50358a263862819c12d20630de41d3502f9bf21a72816c0ab033540ae29784cf0a8d3e262888f88a0530e4c136502788d60442812c36b0f5d408e1b68e58a0430db435283b48f77017c0ec475d8eba1eea80fc5f9203b0e3c296869ea0370c8475a5019825a066280bc58103893f360898fcca02b0e4c6fe4f898d4a3962321c6431f1139d605b8e74a027018c0ec471586b60a7c18b81b905861c5411b50118b02070a7cfc50d1f3d403e1b583b2a01b070c805c5850b021a6a727c0ab1c9d40261bc819c8e2b1c7c38a42c78c9e0b1a3aec75d08f9401e0e88ec28bc317a42f08564a00b01d40825003870a1a72800c31b0f6d1ebe1c887ae9fff0d7c327868a9f830ddc7e04ffd8a1e151a04dc0a701353fee18d829707413fe63bf830c9fef17e434f409b813600627fac2a705c13fce05685f31f8d3fc6276844a9fdf10d42258fed888e3fae2bf83ce9fd319ac09e830c9fcf386c3464fe5815a04127f1c5130df20e9c019809f02460062163c35f058e1a2a380c7210e013f86267854c9f8314447e04fdf8b56076a7eec05f04e13f6e783874497df03645f74fd988ce04427ebc1e71a3d3f063508fc09fab1a842a64fd3848616040e34fd186d23eb27e7c46309613f3632482e09f9714bc26785489f9301c406e4fc79862112a7e2c13505c1189e02f801885f317e4313424f849e0be27e1c05501b93f062f68e589f7f17bc7dec0ad0491189e313869e9f7714c4306425b8e32096a7d0c39b1f413ee61c7869d1f6f380c0d44fb58b5a0f7a7d9c6a513693ec633989ac858f39041634faf9c6e1a2a7d6c39307693eae1c982709f53144c7924fa78ce61a727d2c4eb09153e7e2978f9e9f4704740cb4fa1819a1e127cfc4c70a911d7e3af87cc9e4f16b47934f9d8b0a070a7cdc03903813e6609e866b06153e5e2bd81c29c9b144c7264f958a26067a7c9c06507c13e461c8832107653e3e36f87029f1b15ec7c5c02f03893a1620d8e849c1b01747064f89821a0aca0f0c05f03c13aae0308eaa878711e41e1477f80be1dfa7c3c03503893dfe2c38f7e9efb00e47be4f85801a071a360c0630d813e0e01c858505b6071a7c0c3911bf93dfe01e83ce9e3b00f478e4489807612227bec57b1ef70b4c0e34f7980ce1b8a7bbc5730781174621985d09eeb0a9c1854ea38b4a17023b0c0631e39010e02187610da33a8c037423d859e08f235ac6b50da2025a7b9c585038d3dc6153839706153dbe27084b29edb15641f14f6b8ab207127b4c36f1c613d9e05684489ecb04d47054f63829a04427b0c02f00b2))) (q (q (ReplayFast.packedGroup 6 0x514843509d87164272855d0ab03fa07c462550ab966a079459950a9a15207cc0f88b42a15331b41048b3499e334ac5b581fd19e1429e1d489c2a14b00b41214e03842e09ac71f80b70bee380c4ee50a380b219d2850c27104d616ac84fc05903bd42762fc8b211c07380c80e4f37853a0b922f4c529150906fe2f481be9cbf3cdc72f81d900c612d284dc6ad191142661ac868a8d031a0453e50978d62322284ac6b106e610f2488c31f1221424e2f78246a123197c57646998bd61a62847c05500ba05ea846c16f0361422e56687cea113055c1ee84b4a10f380c0d34f9994863e640d350859efe420e27184f308994206379828f20fb1cbc1d25073870a41ca73ad01d1cea277283cca7b14fa099283bce3913853fc62708ff089ff13fc70c4b218a5a2c82839c7b50f8241be5118acc9e87053c7a1506380aa01ea0ccc0b30331416e141905aa0c305247ec505f830605f402b807aa0b703645eb503f871606a270fc18d0552387a7fbc50b06ca3fdc0c9503989a2060279fc0d11e7d3ffe05e838b157d3fde71c8e149fe706cc0418b149fc7018c0ee4fdd8cc20b827e6ce2907492bde28a8af69f73381c1d24fa7878e11227c4c2e314a612427bbce0703513cfe06780189e73049400c4f2985be0b8477fc03903893b9e15480189d97387c15585649d2714541e38a9f09153a460438083088d398609a8aec9cb709b45ff82709ca716641a84e45806a3b225ffc05f03bd2fa6714832697cb0a045eb4bcd9d222f0463d80e517ad2c960778bc096470aac1a84b21817a06a20d2c145034919fe2ae85590cfd2ba61b78ae8962b06c40d9805d01ad2c3e2168f3f08492c0e02c81d895ff03945e64af7878e1112579c1bd048d2bb61e384d709212ba61228ae585960d4256ec2831ca12b6610d85d095a70dfc7154acd8e6a0e8a563c4d720712afe29581a895730e0c0d44ab187320d42556c145154b14ac0d34a9f89e6111209bc36f026e02cc0d04a998a1640c20dfc36f037e2a3e10b8244951b1804301856495170d6482d4a898a223fca542c38d1fed129e29184a68fe70a0c3f944c581c61312541c52d1f710f5e02883d6804b00947bb4a438a5a290a514c3891451270e1b289c2950300ac7bb4a7f8b0a417a538c5071ffd0f0e01483c294df15ec0e3423d806a08f2531c3950f09296e1b5819c94a700f47304a4f86da3e223bbc0670eed292e01e8eca948f0e3c7028e01148d29261ca9046948f14b452181a70cd604f42594a458a6213542a44a43871e1a72520c3650a161bcc70481931f9a385251cc373026a197c1704a298a523e9a512c51d207d288e2968e051c02069c179869c943f149429e4a1986ea3f8a50ac0ab1e35284629185050a792836199824494130c641934a0586e20672501c07f1403008c31549ff8d46396a4fdc5310d4e152a4fac53d13e71b9c34e44a7897a129a4e3c15107320c1a313c26d04e2020c31349c38a1606524ddc5ef049126de28e819e887b17cc34c4439887210f427e423f8b0208fc0e2474d88423ca236ccb2303c62c82368cbe517d2079c59246cf831a063c180464780ba058a2e6c05d01b916f60388018868f018400c4301806a0062023c00d1c890086729868c803729bc01083010da60d1c27d801f00ce0084180834709f6007c4dd86d300be018c1a584f1068213dc023820715da291c511801b13fe09c458784b9162a09544fa4047808e0c021a3c347157208045404347840e07e454443018602270a00dc5cd00420d1c27b86d31376011c10381f915da288c544804901ce160427d801f140a003400d807f1d5a071c0e282d50442191c79c824d01861b4436c4047804226ec4db8ab11572011c100858f15020f5427d874d0b7a27ec367801b00dd26ee4dd8209040e2ab24ddcad3157100864dd830113e613ec4e1801f00c6017426189c7004228540f68a108043007c02e834100c60d2c13585bd0042289483949bb93e613ec00f830106960d040c58a010b4616942cf806904da26ea500c9f309f6007c0068f490aea17bc2df44fb806a13ea4f9c30113ee169450084e913e5280618089f71402169454684e98aea13a2500c5a50aea07e42748ac693ff0d2c1a08f391fba3bfa4fbd063151e2a040f389cc801300240a3491182b205f227dc58104820712180c9f714a601644888a5709f60c024fbc91114b607ac52b4911922227dc03b906893ef27dc03a906893ef27dc03d491182d605dc039805500b2016c37184f109ee12c41a58341068e15d4261892d04ea0c444888a5313fe286457b8af315d2095c17b84a1120527fe538818b1132287c5148951893e0bdc4a8489984ae2ffc44c491189e20d2c1a0827509ee12c45228a09147229045248a4b093a095c48849f9801a27de016801e93eb129448849ef805a01ea4f4c4d9099e0f7a4eec52d0351276600680dc93ab017c06e49d18a160d9434649c7957e07b455249bf9c0e0e8a4ddc10501b126de55c83fd156123a6397839e8f171c5c39846e394ae29ac0f78a528da71b4c5478207153d1b4e0f681f515711b4636980968c13032c304462b8efa04822dec01f14ae27d407180ed141a01544e1455194c6297a27dc02f20d113a631785be8603293c0fb8a5a803f007c27d84e9088e092e0c6818f0062006200fca5706960d040c7818b0496) (ReplayFast.packedGroup 6 0x78c5a94ce983f207b4674518996a241928c3c13d046d461605480188ae30aa42b84f8b8b023e2a7b1c2a91ec545be1c183a49e7327fc07380eb167d1f763ee828922e5340e529848d05b6122a443c5030a0a14044434ceb86ae0d644464ce580663ce25e1cdb11b960ff45cf4897a2de229a447c88f112d2d461ab835506b2215258ecb51163a2f0c0708b3e963b03940748b1c9777016c5aac02f00f52d465ec8bbb01de2c7a4ffcbd713fe31ea11bc527046e069a572c02f20c50b3e1678ae4900f234c403904510c92d365aa8ce516a207a41008b4c99cb2d5410481f316992d465a881f519c92d565aa8ceb03ca07f45a64ceb9a52079c5c14b559a0633ac0f88b54a307460c5e180ed167d460e07880f316392c9663d8b25166d45ae8b58972a3030aa40928110a2ff054c26884b08fdb017402f90ba8fd31fa43f6517d80b6040a637c25504a231ba82ed05d106145ee29a8c1c8ff3039c0758b9e8fdb1fb4463828b0ff11fa614a87e8a2f315842ac8660a2ef017402a817e9c370d6470d9098936f02ac4db4897912e09dc44851758a4e0e0c735c53f1cd606a28b9c89105161f7a8b8c96f0982258a8b7c319114145b61c5906ca2d712f44b7488f84fe0a2444750338a4e0e0c819463d85c218f47eed0d11fb91fa613f82890fd11fde1aa83590fed1fb614082770fd92ab67008e05042e0e5c5565169802a003409d4c1183720a34608516794a64044769844885870474161910e8c0f1c242cf8606a2cb38dc3465163853e0a728afca4b039216042224647a2be191a86bc00f21ad4586007800d01a9457e00b801501a50bee1c38317053e0bea7d1c35d0a123e8a8a8c1d91606018c0bc412b8a3a04ac8a84e119c2228a28aec1451ccd456e0ab8055030106661ba8198a2330da41c99118a2b307a45d04b21871a2c828abc5331dd9446e1cb911aa2ab3e748088ed314963e6c880469598c23e748088694a2a706e46265151815e066a8a7c3590d1919062d68640a273156489c50c98dfe0a76108835b0d79096637f87030d7a1c6414e90c904b145361bb8350a2230a6c6444e1da22238728a5c16d0361199e2c18666a293005c00a80d6a28f0f3401f51459cc63b14247463f8c7e198a322c64508d60aca8a1c3770be6443471742c5853e0b12875c38521d54506823867ca27f32245f080eb198544f66448be101ce2d2a89dc68505620d4221ec377087938e68878e3914e12b361978acca273156c3075137855a0c2a89ac39522670da41da51318bd61a4a13ace051c02277480e80b704e944be19b910684eb17dc13a512d8c7a19ea895c5a30ac944a619a830a82c30e640b051278c7a414433d51139c0e1f0a197c36522250ade2338465056508c619782b704613af60198ec89ccf0e243398ebd1451271e2be8e6683bb412c0a881dd138d44962c0911ca24707441355121842e38c4122911f806a29ba88ec02f038d446e7028e011f320d145565119842e1c043e386ff1559445e2bb85bf0ac2198a88ad0ed09e63a32889c6f31c12387415f8e14a2230b0470a510f86ba142408e81929dfb142c08e82c69ceb0dfc1d1470186ca142c3798e090e012ab61c78e748f870e1c556471f8ab2198a380c9c30f861a3237ac03d1df90b0e37a871f05850bee0a2852b05f61c040d3420f841e1c8a1d8c393076144361248245221700d47b95109a19e1ac2865c03500660b724d5c3730d3125764ae8673135527fe0748b368cab432c3964651872627fa2aac6550aaa1942119c35504653ca61b98f290d35441e138826d00be3ae2882c52d071e069a881c3730cbe145c34d4a23871e288a4eec38f13b904e61e681391cc5440628a844d09e6124a87ec37121f943fe873802f05b943f60968f87203143ee2b085bea1f30d9c75a4b6b83e62daa87bc21d01422a1a87ac57b0aee0b8a879ca53089143c62fb80b704dd43be264846321db0f1c73150eba1161a7a874d01d1f6f0e3c2968fb6a1cf0b7486881c4a1cb015475c45f58b0217d277cc6871df1438e23184c90a2a0f1c245455f8abe17d2870ce0121c217dc80e50e1870e061c7028e0113ba0bd405b8723041e09c286fd0db00c609aa17ac3890a5a290c17a81a696471a1459150dd806600d417150db84e209ac2d581dea1b32d0c59a81e91665435e00680d6a1ab11ac27e50d386aa0e927c3d0d11f0e0b727ccc52d071e38147008f98a1a30b742c282e095630a9c5584f8f8e0a0cc2794c2df0b023ca207acf8f01e9433e28d85eb0d35433628d869aa197380452150c983960c22863c3850749431601b8ec89c37386c1d250c39ab6003476450b99c3638520b0c53302c206d2854c5ad0cf5347e2d7867a96cb0e546fe4b5f83fe347a0eec1dd06152d365af8b4d03fe2d92803d0a9167231940fa8c8e9faf11ac2584ce39c520e8a5a7cb4f19f23f5c5bb4b4f969e07d41008ce299ff015402c826a96f705548034b5d96f634940f38cfe85970dbc16590b8969f2d3c0f48b5ca1831a8c34c50bf86ca387285ec6a9076d421e1c7852d210e4072701c38f1c0542ee1538306a14f022c85350b984760d4285bc7b51c0228a285acc6317ae095c64149d3a166274c10289e4a167273c5578209157542c60428d5b049104de28c813683bb16bc02f81dca15f015403d800f01a542b6295838f1452)) (q (ReplayFast.packedGroup 6 0x29523a1c05d1d710ef655b820515a1047e1de873b0f12047a1e0cb0d0f8a3362013c0270781001e24e80070e8519063208a93040a2a42320c1f303de2aba2c2c49d155512ae01c8f7a813717e44be40418956026c02083e9069a0cec27783430c82294c8ed85a50b3e170c2c28fbf04da3fcc06c8a65069a0d0c136889913be27ac4e789cb137a094c481489987ee29a2320c09b008229944e283f114c1164627c84e7088e13ec222458589f2139c2c28a53088d16161a6833b137512ae536804101363a7c4ef83fd15cd026e020802f013629bc37a84ab23c22bba255c09b0dea00bc537804123c212aa04dc0410b0a47841a1834d0136015402c826b00ae29545078899146916161f4833b06923dfc09a89d70b0a2ad41f98ab702ee16422c2c09b00b20eec1f4858723b6275c3208f7f00aa015c4f085848c832a6c1f98a9d02ee19022c2c3e906860d3413584ef036a0d245058a1d07e60fd45108a6d02ee24b4265859f060e16124f0c09b00e20d0c1a6805500b209ac12889030ff60a540f5890706462b3a4ebc041013601c41a1834d00aa01641358ae714362a5c5598251120703ac3fd4899868613bc0da86870d0a0d2427a8a6d0af615942d0859f062212e444c8a728c830cec1a48a9d152a05cc2c8c48305c116162c28a1303d6285a2c2c58515262aac55384a505e609544814585913207ac56b44ab95c60fac57e409b86760d2404d864109561bd204dc3e9005e01ec2c2801700820cec1a4859102e605dc4eb809b1f0e07024ebc4f909ce111a2c2c02f069213d400c85850c830fa4017807b00820d3419d859114a63efc2e1864113ae2b9c1fc8afc93af102c1f98aee8c832bac8ef8b068b2316443208aeb07d62bea320c3ff07da2b9a2c8cadb15be0fcc570458582da05cc0884041808229842c8858523e21a1c27c834f067613bc273834909ea161c37a91db096e2f6432085a9026a12ac24783b91602102c4eb8a9c8957120c25549d783e607bc55a8aaf081605dc55b4591808244ac2c88ae3138344ac2c38bd9154207b455d459180820fa410381f50b2239c454a45918b0e2f6454845858082275c2c38bd9139644ac2c889e4808347c402084010b091c364e5859183de273a2c2cbd9156a07bc54d44ab82e6019e0bb82e0808347c4202840907d216142c085590ad60b9c7b6804100ca019c02d89c1139627844f389ed137a16448f289eb0b8e095c38684ab13e11c3631c82f70aae1c340e751f194da44ae2bd912a97b31a1c3428bd8a3df189430c8ac0a3db1a14854c5af0cf112ae34284aa940f1a1485445f58c4a277a255c5ad095619e2120c6870d06336450382410be947ae5628639158547a603080d6a3cf3fcc59251e58d0e0d341a185a91d5609ac307512b8d0e1a1489551e3896219f2582c4ad1f252c061a6834304da0d241848b05156a2a6c5678b0105e2094c48251e1a3c20fd42008adaa3c32b9c1f78adea3bf0fd457d51dd8ab219e28edc6870d0a161c2b243bd8ada11cc1de4b5580b22d52000c3eb0ade0f5400083c0a3b3168c2e0432ba1b208040fa8c4a84bb0e0414283a506560972740c5f91d0139ae22b80bd1cd5475e2f78632a3ab0e0c2938e8aa3a70d8c2ec80209cd7149c2818e6aa3a31cbc39991cf8de6382439591cd8ede3852885c531072a06c20ddc573037533c616a910a96b733c40f881e516b53ac605584488edb166c7584741804e1d043b64c1798aa3634160c2c1182d31966278c6503ce2ce28e5cfcd1be940be1c28529205e466a8e4c4f309ca122a4f7c01313dd27ce29289f2878b145424541bb83760f12705c50d098e382a8e3d0bf1df6069a8e2c29121a53f16153831f1f89470e1b487aea38314143ed50c186da43022f1c5a307bd17462f185d09d7f084475f8a848ebb29c4327875ca37f0d740c951b3871a27d2848d1b308120ff46a14f8583b607642ac8f84958f04d484845198a322b1a154c357055106961c381a4a0c3049c8304a458a1a29128dec577102d44ee1a5801b0ba60ce412440218a060082671c35719c534760c6913a96a72d4c68e4e7f8a4a39fc29e4b8b971610045d551bb85be122416e51b986c61a2a8dbc361032946d6199830a85530d841544ce399c606527b1c1251ec5467e2bc919ea2db02f48b6503f817a40fa8d8c2a702c53ce603283e48027004c00680b497b316c42b24b1f8a4e1bc43798e050ee606a4075853e860b0c1425749ff93fe3ce458f80f317b12ca610081e71a591fe63fc91b101e62ca28d9cd4907e235428d8c7f917ed2dbe5bb8b6f07de2dc28d7c361032546b61b9869a93e727cc29f51ab867a0ccc16f51a98a4a0e1474551a78a3e1a6a8d2c4d708552d3e5a782cf1576273c0fa8a90a1670e1474049d393a642ca470c345054e396a154c36511c104a600882a90252439a2b8c4670ae1318e59b8c7f03ea318a8d1c4091b3d2ac60c58ab0a34317b488149d393a6080c1038ad4a33f00dc1e7519d86ae06528b9d045107d1f768b982950fb9466e1ac90c6a3333dfc2244f6388d63d8a8cbc1592175465664691939972082459f4fdd88da3f728c8c5770af60b7a8c7c579079d25c6281850112e146363398972a3170d5c1aa8852a30722e425e88bc93eb14944fa4b25a3062c9268eccf71a3a079c5ba4ce98a3611125a9cce916c6) (ReplayFast.packedGroup 6 0x44c7fb4585811641dc4e845699aca129461c42ff8b1a101439b42fd85fe0bf22b3c36b1f59154e8488b6e896f197c7e2448586c61764281868c88e73eec8a044598062182a013c56f004d07ce0f98cc5196e0fd46544413882630842508cb28827127c24e8c2a87ab0f54602847318150f5623b847519410f0665c81ff19190ef6083862a868716d446041f383e632e41fc8ca683e7102c1f98caa81df14342a34067876e0ebc1b686a8809307ec0fb8c8e808326c42da8988800f29a42c886f506760d2402480ef000e120c2428066800f001c2c891db068601042d78640808307cc0778591000e0d0c8ed804109de13d432085b1095e0f1c4c3425186ca38ac4e841f3877a125c12881f2877b001c1de834381de01242c8858709ce13d41dc882084a301242c88241882e3d420f9ca65093a29e2077c4ef0b22161c02484b71d3613d48ed80ef0b5e12bc52980070b661a1c3428ead17a647bc4cb81f315ea2c6c24e8b0a83e7001c2c88587009212dc74d91db01de16bc34386851d5a13bc27a84af23de294c2d98bd3132e07cc12886f500820d0c12681d312a619cc12080f10aa50d0e581891304fe3e044b441f395662b1424e8ab681df16442c380491d36001c2d98a5301de47bc5e9834315222adc0f98aaf13220ee42558ac308ee28ba1a1c59114a6001c2d980ef17a647bc2c380491d3607bc1ea8a9d077212ac55489bb145903be2c8858700923a6c00380ef156e07bc54e40ef8b22161c00380ef06860f04255864081df13bc2c88587009212dc74d84f523b6169c257800704a2162437a82b514a6010434286830cc203ba1a1c5910b0e001c342868308ee19841a143d583de081454943c1945e07bc5164343958607bc55440ef86862c6456185ef01dd0d0e2b483430c4a03bc2db85ef0f0e2bc45518cd91d2e014c779434395662a4456280530c723bcc3d1865281df18944d081ef0b0a2a5a003c0490b22001c2108a6c800f01248f882510b22476c37a8a5300820d0c1a48f7f01de001c5788aef15662b2c2f7859f0b42169457a8af906122a5c30e82f11299001e09a8471056a0cec277834909ea0b8424183d50b42170c25785ef078228cc0038b0887ab2b5455d8a31160e07ac55085af000e2c5a077c5911efe01242c384f5077212ac0bb8f2a80931644024841301de27042c891db15de169455981ed152d03be209804901de081c55940ef8b221bd4209858717b216cc3e240498b22104c077804923b616941288a6d08b22af427d83d488b3081c209c25113ce273c27d89b901e20f56082882c809316448ed804907aa273c2fa861d13ca167c4f543d58092104c312861d13a616441ea91da882703bc0248041152218443418ac908b214d435440498b22476c02084130ace03bc0248a911e963aca024c0410b22476c209856700920f562cf8898809303bc024859123b6162402081ed154e0f543a38759146d159e1a68343139e272c4f2859f04da27ac129890d0b72244a077c25101e603bc55e84fb13f9104e2d985910dea1f14386425188261e6412889e5139e159c0f789ca8acf1e64209825113ca187c2c885d30b0e1a1c3428ead0c622672128c7990b22294c2e9834d067609248ed89bd0ace16ac1288aef156607bc54b42518b22476c2b385a70b56294c2e9834d067609244de8799008225ec056825102d61d12128c343069a09ac277834909ea06d425c8311103e107c4a8890113ae240c07582510fc620a40a28a3a93af284c50582f7145524064808281101125461a1834906222adc5488ac512a228fa2b3c59114a6174c1a6833b04921e641a185670c6225ec138891313ae20ac1408a5893af16444e2c0ad14a525ee2c886f5007a0d2427a897a937b16445298417015a2eea4ddc477132125ee02a80f901063ae45138f431297339408847998b22294c2e9834d0676092420991db0b1200f402084ef06860d242d9912b0b3e16842d289c50f3210847bf80ad00f62b9402b8eef036a0c4440fc97b129642b4455479993b6273c4f589cb0b8e094c3cc8eb28827174c20989bb0b22476c40f912b0b5218c240fc59123b6010440f85b912fd207e2c88a53069a0cec12491db0dea010431885ab0b4e02b43e284ef09ea12bc035842b160e2aec5778b1701e6127440f49bb882601ac2e9859123b626ec4e089c513ae10ac4de49d789de13d42d085a5095e275c0f68ab715662b1424e899693af13bc27a84af152e2a742c2899693a72b040f68aa6938b188c30a8abb0b3e2b024ddc41300d6174c2d989bb137b16442c384f909ce13d47bf844b13a633c42558f2a937716cc209806b0b221bd42c3842b17b21f12410c4ab091d1f16035834d069e0d0c4e98207169d104e2c891db082616ac410841d0f8922660f68aa08e8b297452a81f314d9159e30f86151621104e2c888210826107403585d323b616245298041069a0cec1248567040e07b455085af13a633c45778b1316222c5c024856d0b8e18e47ed83d48acf1644410841d0ba6294c1a6833b0492104c03591db0b121bd4020834f06862acc5608abb0092171c2b383d513a62d3c3a28cf10b5e47ac78348218b2213e42e98a5309ce112c05691db008222644dd85a50c622084560861512f920860798623104126ee52a81ed14b122662c891db0b3e16ac3e2ca6d03ea)))) (q (q (ReplayFast.packedGroup 6 0x7b46434d2582ee324a01ecc871a4a317c01e8b4914ee328456cc1ed18e100f653b8ca118e200f47c6842115b2418c7bf8c8706de34a40b585710b863adc7df4d2983d6324a692c78918e2321c78881f916911e260f18c868ad700c42b5478799460fac660456b80b6105c03d40018ad61e243c3873b1d2e0002691c379234d1a4e2bb85750d253486190867c9a37091c682c6f5089133f608e875c87830f0462a4ce586ae3a2255dc51d15752c362658b0c9943001c78e4761800e1d8225bc373096d323e0038f6095b315ec88e48e18bca2b62194c33d11c108c619482308597001c16542cf800e0b3a637cf83048d31b688d872c98cb0e0c53449c1938214f2631c3770be63ef262dc0ad212530e6341914c986b277412a901c9867136475d4bd5853e45723c0c78117a9309626c854c982b305469281e91ad930560f181fb1a65304e1ab83830a4e273c1d280e51eed302e292904093130ddc4c44bd78a0a2baa5eacbd517b6094c5eb42f98a4a0be2603c357239530160b5817709652f162978ffc977f143c8154b1781de14347d24b1196222f141178b17177d2fa6281909897b342e41d14bcf93ba43c480e4bc18a4e14141d18ce30e5a022c702903703512eee292869e85e7140c70d41a18a3e0682178cbbb05e60bc461a42f385ee0bcc68d4bbb9a820bcc61d4b798a4e40fa2b4c4130ad12d3e34f86150a7d24064808b4f1a42079c5bc4b6f982630540f78c1a96bf341469e8229179d2d3e0fc81e316d12abe06a8b1c8c832abc3204b398a1e3f1a195c32b21b231b40f38c58966b04f47334b1f8de638241978e1d189d2c6e2f7844a963304f488248e98d7a23a258bc22b17812c4e13a872c962308bc62d8229190108be117822d18992c3632f8f649617168c797481d903a2c262298451105528f61388a3d04d52c1e2f986a896033cfc13849bf937e069a57ec38305063ee481f45d187361e1210fc21f0ba12bee25f845309b92be61cd80cd03592bc61b585131f2a2bc41d34af58a462b02578d10b15a2298a577c3591fce0e92575c357012642048db46c58a4a14043628a7095cf3cd423e46dd8dba17fa571c357103e28d2570c28f23352b7e09e8adb9c0a150a56bc6f31c1242fc712868a95ab0e144fa42f385e60bbc69142f198760bc461945b780ee01cc00c456b8b1e15ac1f785b695a3020c0198e0c959f06cc199819e95970b8c529910095930a3c5f49030958b14442988379074e3e5482c87850362020c7064a0d842e283471f4ac380c20f82560c5010a792af63e387cd0de61c140d48a03a17e280c4e14abb879202bc2234ab78a1e152a55ac14b02aa2a72540c40315012ace02d8f40955f2abc59e83ed16752abe20383fb192d286e281852514351d7623086758a0e1d720ecc67506160762536c3151ce9296679384b0940f13bc27a8a0723c5139e34284e70d0613d433186650b06123252ac6651d8a1232528d063009922b671c88ac8d0f169484f4445888a296227cc50b19c511162228a6d03f6001c528444594fa1a1c27c868509ce29542d2856509d215e4222409b8136243252ac00714a229540f18a5895570e0c1ab8505032a1bcc58f907c95532b747038b20954f0a6c22b8e8a95470e5c10b82a704ca387c0c7913b219600643f6912295430d1419b82dc846b06e411a4a9d813a46123d5c0a50f55199e22086670d351b3e367801e9537318c54d8b4303da31b254dc20703de2cd254bc31b05120c9a54ac31f1ee12a4e189911a95230a541934a8f894a32a2539c3531ff529a614790d294cb0e640a8831f1ee92986066904a93a70e14292850313a529762f99102887b1ac421e4a578a0a287c7438a34947f115c26e47999c0a38042a18799200528ee1ac8ed0946f40cc76882551cfd1b9e29284510dce2a1251ac3570b1928ce1b281968f0302dc3c04a31894a31e217cc287071a0be218ec391063928be1c68e8093fb0e4c71f478198de42d218ec31d1ee907963c081e503ee07ec0f18d2883cb27f40f28b5e945b03541374a2b871a3afa513c17702d612d23a0c39122521eba2b7c56f0e81288612f82fc943b1aa41da4a1b8d8a1a3250bc3210f41284e0568446941f05d41db4a0b86f21a66350869893fb346c0f48d3a93e30c8471a49e1972627845ce462b819a18aa4f6d165203927ae045810093cf0e0c8e249e5840231824f0c3ef176d006e00d907114ad277e1c083a493b70d841168194869b001c1a6833b0489275e1c183571c4d274e1ac8e88939f14141ab91d493970a9c87349c19d0e0e8a4dec079020526ee08e89a08927145424943b3863a0eca4dcc0071e1d26861ea8c06932f145c35185ed204526262f68a8e930f1a8c34b41a186f206823e2c3670f8925ee28e902c92a30dcc170494d99162ce41fe8c8e92070fc45a1490199fa33bc0f68b5891330c8c1db48298a6645fa410c0790305207e71481928f8b0a9c18e82e08f470a9c18e8391060d1e6e1c68e7e8f3304f433584b48eb342ac63247478a4a400a373c6e70a711d162098c248ad315a46a747378a5e12c2386c3951d1d1c2e1c98e9c8dbb1e6c36e80c28ca70e6c82341bb89c20e9a015c02b03750f6638583d88c83326c65483f1168118ae1cd81b28beb143c75d45af863e465a2d3c38b1cd516461cd81b08b1b0e141d145898c92) (q (ReplayFast.packedGroup 6 0x3fac691498389961ab466649518882348a2b7c19f066624f40d68acf029e15bc7a1493d8192031400c48e9a11e06b23fdc39b1e7e06b23dcc0c902b915be276856e8f1b14443528548807b14bc01e47899cd200641e6848c87a304ac1e84787806e182a3bac4a11485161e25885ad05cd0ba617485868edb144435545878cfa19cc0004585878e161c3248e932392174c2c28e8c8ecb13647fe47618d4e44ca3a6c5310a26152a39fc35920c91cf6250902e8e7713645e2473980f203f2372c4351cd11b662998fce8dab244c05e88b28d9b08e416741b59e7e06d2365c26b0fd11aee1c2821106aa23a2313cd95176e07c46994301842e0cd41568245060238c22efc5df1b5e0fc46e345df88120ff46ce45b19c0a380461a458f850a273a2c5c2a712a114661e384d70a2a04bc28c83bf1eae119c23285df014216dc2dc842c8b0f14547fb8e1502261efc8538f568b030d6456990988ae701843ba456f8f561cfc04444cd82461eaa196c93d134a193c4d94225865a089c1128fcd032913162f78e4a89571acc661449586aa46a220fc21d0111107601c8a6e858f0a7c16343d78e661cac3968e01070a14942818b4f00890f4e22b904287a3143c2a384ed142a02ac7f68b38878716d467c43bf95ee13cc87643b98a3644c20fcc6d903da07e45f1430586a646a217ec53521350bbe1c68e0e859705d47a2426381560412130c513205508fe29880ef89aa03ba114c5311d9d081e5ab82071a5e079c5d84207840207a45b341fb86e226da0ddcb5b1a56341c0f38b86823f305463040978a4e2bf2021ce011c0a14b402181a680df115c8e94051853e1af2027c5071c3501162818aee80873fa4521403d88c6131c259402994a600e424840279cae0c12002c4cd1dbd000e025807f0d7500060028cd50006328c0008401198100960dd81b0800300940008b48804b00142558cd48003001466a841f000233640138c7100b2009466d800519aa29dc53c84fb0b0200bc7c58c871792071c4dc823f047608142d88c9319660b2c17e90751606098c5ef4025990e001466a8a7714f2081c0f781fb040a2d246388c5f192600bc11f82608003001466a80031946321c10381ef03f608143108b4918e2317c6498001179213142b78bdf0efe336a000c3b919be00a40028cd50006328c53b8a79047a098466d858b000232cc20c802519810006660800519aa162c0018001194500a60028cd5005212ac5a44029800a335420f8029000a33540018c87040a013c6498ccb077205ac0b8841309220f5425a8982805300f4013c00519aa07bc6434025823e332a002c00518e210740138b490052332c0bb8027169200a4665816d1856108c012800518e2324c18682ef129d00a60138b4919f632cc012800518e2000c65180291efa0ee46068cdf07861ce474b876d02d6104a014cc93000a31c40f58c86804b0fa40128c5f0af600a48ec8cb28053000c3c34027800a34f2012c3d3000b00145a48cc1004e0094365402799822d240798c86804b00145a48ef7185601140018ca308060f5c606802900de1b3439d83c319be46f40128bc919e22a0462f40258006328c0128027077e317c66c847105aa29fc2f68664800b000c65183d7181a00a453b8c8f18be010c0028c8717be2f246608003194608a404b86d503ee1cf4649802502ee0ffc665400580862f2453b8c8f18be01643bf8c8719b633041148003194603c430e80050929010e0018ca314ee323c62f857300b241ac2d2909f072e0ba41eb8c0d005a010c3bf825f01f2189c723892519660fa4211814b199630ac028858680872f7c02c8cc100860f4424ac49519650f46615804b0006328c53b8c8f18be15cc2d2909f05d20f5c60683d107d6161c66581770b1d161e2098f0c808729dc6478c5f1dee010a1ebc6e507ae1b947be858718bd1b2e3658c928e972b440c046e59926163c3658b488b1f29dc6478c5f0087324c0fb8c8680071d845a4804319aa000c7888c708007321c001804319aa078c62f8f7d1a51010e021841f98be07ec64340438006010c7c18cde8087010c1f4874d1966163c3b08b49083e332c3b28c2b0f721d2c3c68cc10dca189464347658ec22d240b280028e9b1d845a4874d082e010c66a4761800612ac66a858718be3df46498a7700761d94615876103e231c23b2c0030956335477a858718be3df4035813d03011b2e1018c868b0f07e464344ab840e321a20ec78918bd0f4e3c48c708087000c0218c9307a6317c10083d782e22d221e9c5870955010e001803b03fe317c2c38f7f026a071a001c003190d00f67388c708007000c66a803d0086013e1028d248087010c01e804f18be000c6608cd50c4a32cc66583f90b1e0f4c61583d70e961e343728cdf077205f21e9ccd502d608146494043807a000c66a8ab30b62010a01ec03d1691013e00181fb19a9010e0f78c70807b000c1038cd48007321c0018cb30e9a2d247bc8ad88007330401e8bdf009e321c2bc8c0d01d6000c2cf85c107a229dc1f48421083a2d24665801d03da31c403786cb1d2e0f4c20980631dee328464981f718bd000e643803d17be03ac66d87fb07d210843b28b490006010a3fdc03d190e2f7c07587fb0af23a8a3fdcbdf190e336c12a8c7104de078c3fd8c5f138a040201ec03d00aa017c5a48d3d98e2) (ReplayFast.packedGroup 6 0x326a36ccd590d72374430d8dd88d73185c3108dd28c8b0e4c1b4854f0e16191471e8e3b1df23ab2322c393042e436c2a78015185518ce5b98b6103de2e8227ac4f50c8a0d42300c0bd116916261af835d10e913262088405171112be1b284ae805700ac4b544af8f8e473c3e642698a2e2c320dfc45712d105860b088a482bf138c54f40e1826a43ba015c82d01c214d42c4802b234217bc340815f0d5a322453d81bf0c66330c300860301d63b2c1348be082bf1624015815f01c214d406c91a10d5a44fa255c463095e0194776415f8a6a038434085ef0a2a4684231818b0a662c0427e8435162a0df429984630d72057c2b881af0032018436c84b9097613243358980805716240708a5d08c611c407082b5044214d435984ab21c60f1c652802b099243b416d8c608b13317c2828aab01c2162458085890c22317c1ab8221070a243c2f68bb70e5a1cbc3998e010de61cac28d8505233a022c3a38a1f02a619ac25d903d0895243e1c28357176e0e14282872f0de637d4399872b0e5e38244878989143d2ede1d282831229262623b8be9133d243e3978e090e5a38044ca890f2132453c292869f0e8e15b45db458998be0d5c282899d08ae0a6c8d4443788ae0a6c63642f988ae0be21edc87909822212070c82d12d637dc4408505155637dc0708437110224dc4c48457133a0f6c2c4498986ae115c4c98829133a443c4c486f3122a1cbc4efc28313bd10de6fb843711021414555caab116910de62f85330316038429a89371816118c2648437181616262c4899e981714144c98c0b221d20a64c985cf9c72267a21bc68306ee145c27e815310523b742d685cf0d6217b44c484370d35173e2e78e8298bf37dc4404589a1c6162487740e1905a25ac6fb8b0901c110f629a843c81c3038445a4b0991022b762828aaa95ab14144bec50110f921c6555888088d7324c46243c58a06141443a41b58a0a14044384161817a241a070c46b036a118c4be85330316111429a83c50996054c2c38edd0db205842d68f270d5a44b407043c5831617b428b83770d36132c0a98989086d03861e28f0901c11ae61e680b1089106d60da846b88a625fa0dad053036a25f4717912720a226240a985ed0a66412486b82e70c1612e42798ce8860b047457141b58a6a19940da8bd10d5a33820dacdf702a6221c4be85330bde0c141cd8e8f190e2b54299846b03690c166fb830509762b72182c6650a6a0c148b88bd10d5a37a2182cdf712fa1ae41828adc8d73054c2f7853307363a3c2c386b9036b2c2405881b496134214123497d8a6a21ec62f458782a614cc2c38edc895721ec29a84aa90f72c2422b897c860b221c182893110f6261466dce39131921ee1a9885905060e041d2872f1c1222142608a7110f532ce418910f0fb50c1622984c119660c1256ec4dd0ee61de43798e090e6a336c56e8941221e223256ecadd14e223fa66dc9a915ba246266ac0b11a35184e6eb86131bb5332e734848e9207332c66a83ef1205335665584091679332e64b8c9d07fa2cea182d17109820c1449c4cc1831a43524f0c9e101460062659c2831231328e14d828312412f4649589790c9e25ba5a7c3850ee241bc3bc4aff89c63dba2f8c8311076193c40245e58be217942b249e19966006233bc5030a0220ca32dc6770ac9195e5a7862681c7195c07580e317a1195e57f8d60836b0e6c0da44378d0614cc23191570db2195c27e85ad0cf6196c0b0843723d1177e2ef89e093031494651869d0a061f3439584dd08a62602070cba917f603845e84cb39d6e2a1a651c4630a661b6425c84bb0cd627d2643ce711d5638fa56ac4b9096212ec3358ad494130a545044a6d86a629b261cc157190d06ce1568c3882b714cc1cd81b30362056c79f4ca189a24222649c8b90c9e227a643c14d00311b2629386c916f1283e507854c81eb2de405e80f498e30f1c2698426958b0e6c56246e59f4e2bdc1df80130dc92626717898906ee17ac718803516023dca376c14700171bb40054bd7870a2f5a636c3570a0a46a262fc6b1198530d63d4826c985738f41594c1581b22f72609c359065e4192606c32f146900960a4812300492f8e1ae81948ac715742b14bdf80ae058a5e4c3331fe51da63b4893a977b0f242244bb78c7217f42fd878f8f1e3c2a5b5ce3714e11da632789a28e371c6c3b44b5b89ae16125abcefb20992d3e1048b6a969304b40be4b238d0a39e23c7c78f0ea52c061cd818b0bde0dbc10b81bf1ed22c8c1a680b1151a387c5804b2181e22ef256cc4250b5a2c3a569cf3f21ed12561478494812f0d6404b4aab9556304c07180f122e928761c98a1c84b30e3c0c38b21017a0844541866b04b117461cd85d10362052479f43018bc20c02567c385050a37ec54249fb8a1e27ea559c61721652a0602580bf0d6b1bcc35a4a7f8c923caa35ac3650a1642fc0ca810700461ad217ac38f030e381470082f50e4500a60e08f9d005129e610b839704ca380c591834d03a6178253bc50b0de21ed44ed89d08acf1a9c2b343d787ae466a512c3c9209d26e61ab81450a5626fa2e7c5cf1cb123a609580a1015e3d0c47449a598da47124a8c51f0d06062422584fd08d602ba244c379091228944a881a0815f028405780188adf25ec055851d0256048c2b742ef84220bba244c03b0912))) (q (q (ReplayFast.packedGroup 6 0x341462d47898a2a1e225b4cab519262a7229bc07502e214da5acced308990b26538864f023a0b22540c14b226d07d61c18e510e5a1cbc70281a91502069a0f3c1e716b234540fa8cee8b5f13242d74af3866a3d320f4c3350221079e0f381e904022da20f3cd3103ce2eca4ecd07f14d513264ec84c9080d27661ff840b081a2e3232dcba117860fe45ca45af97162e7a007c00f13b1136e631833f06ee0eba053c0a715e50c1e0ec830685af05f40bc807909b5075e19f831f02b23d8c2d7865b03ae3ada124c18105ae05ea0dec247049206f419f82191e8606c40d684eb01922e945db4d07853e0b0a67dc5591c76396a678c0630301337e8248f631279252e7a184e309c206c40d7833d0192252c49e4cd18a120d84396872f1c0a1bcc4ee9105233a064c0258095011e1bb244cc6a31131330687f81788f17145c3c54c93855a049c7ec4b859b0a363c1fb8b848cab195451a4c8d99822a72643caf5221d1e2e2f5878a962311245258b108f172a743c54c6f80f2135c0c1451f82fa0604093813300e2006410e851e98db088c391444d949640442264c6b89ae0f1c827478b8892112c1e6843500311bb608b86ec8a3f049c7348a9d150d08ce10884c50f1608ca01cc3790a3e402c01c4c6980f240e251ec58720910aae1a282ab147930ae33e895d0001268610b89a098170e147084bf18bf20a146ba4be5a0a239ea4d0ca61073626825f0c32d1aed2f6615390fc974b0494098801896931bf43e14b21837a006258fc5f913d9291e77d903e8a5b0a54644445f8a5a061c22f8a46960f14342474a7986de29e256bc36515ad2bd61c286f10de616c483e4ae98a162baa51bca3707bd1aee13c8315053e1aea551d08b20052a4e18a828694ef187466844079b42372c2038ba085cf0f8c173917c946f2b0c51b41b3842e0e5c0d94a6798aa2e941008dd2946f16a4738826e940710b42d1842680a30d7c02847fd820e280a394c503229d0ece1b383b2853b0e348d987290cda19bc14e4767843a00620d0c1a10ff90b8610e88dc854b0d1419b82e0853b0a943b3423184620a724dfc67313e926e68c689469343033486f8af8930328a44504225870a244c1ac907305ea08944e849138e5a29dc8694751851a454a22fc45f0ea1243654986f091c30e148e248dd872e3aba0eac1d504dd232606380cb00310abe00382ae9097212c4f3885e918f06e444a487b84ee454a414c13d238d20761c691628da3355c69681eb1b0d0a1e1c389b883f307e436841a1850e037c0d046b98c461ae23f9c87b10391e7e1918b488f3712f457a42e9892e0ba22c4c3530b111e660158998859f38d410b839322760da4167470d86ca2c7a385c35717b11b361c189be8d7f14943cc469b86ca474233dc34d15d1195e1c182368c030dbc55145e586ee17b434d45bb86ae28da2dcc50306b227022a7c50506ae270227bc8ed098b0e0413c90d2850f0a1c4848293118d0a1e143827b11b912e62fc8968884709ec46f43cb851e0a0c46541a185361fcc14788c88073072401c803503410bfe6018c7718fe0bfc63e42af842e0aba015c02b105902162fc879a80e71144517402b805601cc7e8808481eb395c2d2842881c714541e5848c810b01cc0158369097244d40718055010a42c444c912481c701cc25c80f5098a17bc31b80e30846106c21080b101462c0c61c8fd70b6d13160158073226a195a25cc4b901b201cc89e44b980e62682160c67b09690ace3008914810b02146ad824281c7038c4c08b2117e102ee05d80b90d7d099e15e82c080e700ac0398217072629242dc84c5220e00ac03985b9098a028c0588c3906d2085c2f78245069a14d42a7901514920e4c133862d1d423ae467f81c70dea157458182b30642401a159c2170f3e0acc25c84f706a116e629a802b0b7201ca25cc4b909661344643454f8726085c1b4854f0e1616ac2f285b9098a17bc05182450b760abe0e882af0d9e0d422ddc5ab213e27fa2dcd015042e450c35443018bde2c1a157c2af03a60c022b2cd1f097111a60e8870a859f0b3c12141e385320a044904073805601cc52480d880e7243401583690e1a078c22b8bcd13fe00b448986a31bee028c23483af067a01cc2db8c391ec6409c7348881105224da234c5ef06d200b453383ab02d61b3431684230b7610842dc88e10aca11a4581841b09612c0e2708ef08d9b3a543718bd30d9a44e40e349138daa2f9448941e386d22f344ff8c7b005a299c63481eb191a0eac0f14a678f5e2c0a0f1ca6703c607bc62a8cb90af61b340e34bb7868a044475b4b898be631bc7174b878856109c2bc8708921b00ac07a80d9072a14cc5c391e68b8b15742e240f5805627fc524806b06d21ebc5e68b03011603d45c448ab8c3632f207ac4531156243414080f497132f3463d8c6903d6078c0f78c8d18aa32e4191911e970f2924857467b88d219ea58ac5ad22592c3602b805b1f9d2aae28185051119196e1a2821b0cb60c2a034c3dd00d1039e5ee8c8501ce2d1a54fc4571339245e05e8916943f331463581ef18f9268689a802a9303038c5fd45e58d0a17941a6465797c2260466146278c4e195c5c381f51a55262610b83691fa6392a4c0c4570da913d627b84f4921f085c67f807b005e4292452c6ff1c0a1bcc7048771239911e64d08cc908f2) (ReplayFast.packedGroup 6 0x167c2cc476780c639f23afc76721b5180e62184a51b61075630181d48c4f0ba443641bb8c4e3d240dd473986c214140c9465d8f5209ba314cf330c5209ba160c2c10961087e1b985eb219e197432c8a8d043e09bc31885a520a918a61358e3d1c7616a42cc45b1843a2a1a09cc4630271136e8bc8f2106390cfe3b88e01130102964cc806980d2245469e84db0c5237f419e8323014a22647b1838b0a4e0d9c22f833f0b62221c36480b7035241b437f83db1482267a364c103020201c454e462989b6245469e80690056339c860862908c6145426588810a0a1ce456b86ff0d911ce6293882f148e1d7a314cce7218222044cf87391325136e0348d3d122a18a426d83230a6a42f226dc32309b626741348323014a2b544408085097617e480f8a2f210e1f1c228813d0de605f40c0811300f2064c1b088e28dab13044c540a59ec604b480c8099014a1eac61c807102f118a60ee89151a7a339c29a878f0c52038435480d90fe62fec05e882c8c5300ac44386290ede0e2c293887f0daa06a437f80a70de620bc82688fa90ff149c6ac8d5b105d1e3e69e891519ce09a456a878e8edf1dbc4c8478f933a3564416476f9ab2209a39cc527014e1b265bc882c8c531f5c43f86c88b63132c09a8a3a8b1f18a424244f780ea16f222fc4d10f2a01e4694874b02050b5604288b2848f0d5c2938381098a244c397869b1c0a1bcc3fe854284330e2c293853d176616c43b840a786ca2292034c99912d634f42c789150a6a01a4356821919ce029a11cc1350996244210dc0bd105d08661b787990bde3efc10d91d6814f0e2c5558219097608e42318515026a123c324899f014e386a11ccaab16a20e2c29382390352150c44084f70e5e35043798725132908e65a885270dfe38143798e090e5a1dc426288fd17d2214c3b788f08433075c231851509962d44293853d1da21dcc13c884f15ae23ba0ebc38b0a4e1e3c053c27911d901a629a83730bd6146c67790cf0cba3d8c70c8ad50e7212ec22f87991f7e02b412380a71d6e086411c81d71712397c7bf82d5187201c48bb806888bf12ec56a851b0bd622041ab8af5032a022c2258ff1085e117c39684f68e7345b481980b7105a16ec05687391b0916ee293853d0ef21cd4262838b0b76213a4b6c3c50716149c836853d046e1dcc437896d0de60aa4392433f867e0ccc7df87988aaf02b469485569b0b155c3cc4d778a0614144244d7582023f0c0824d618a0a140442146d58daa20aa45dc5030a0222ea6adc4af203d2c7e2ec8363163d356622b86c885df17e41774d418d36267a697c23b1105163e69e8d2f03f625ac4ce8915050a0e2c29388810a0a0d5c2c783a508a21cb43978e050de606a48ce80b701161ce44bf4d3d83ba22d2699c5030a022652698c7f31ac134be4cc802b034214d484b4d2d86aa2bf23f1c8c108ae1f8a695c51515ad1bb602586ec9a5301e4082453b8982114c29d4829904201e408988290301349630e862313d9347e1ac8503097a346e1448ed099c714141c185270ee21dcc70286f30a8606a46fa919d0236045c0014a3ba1fe384a3fec72503511e5626888208e4b012c3fe8192827f149c7028a230a8606a46718ae3027e28ea2e5c5cb0bfe1c943ca46ed86c246dc047819300461bb251dc023000508ee2818a3a847308ec11c84488e3f158438f41dd83ba24da0aec05f02b934563b9879a90fb21f482288e699bf3d243ac4cdd92e612fc4b141dd83ba2d944b54bbd897a2212565c67310d51ca6339880c853b38243798365138642fc346808b0226174c5654109871a08441b08505030a284473f91b314361dc43b987790bf619cc2ed87230de60a7408481928d8f114c82141dd83ba24da2abc0ad0bde466462d43998de6382439441dd8aae1b1c0fd839903ba247648e85fd85d224121ccccdf02a617f403a8131097621645de817883bb0e64153831f03b92ef61898a56843718dc10d859f0c1d2e5654e8bbc8d2f2a74082463b8a4626622abc6c70aae1a5c31d839d08791a5e0de863b99ba18ec139839d0a6a1ac434b8b9499bb09cc2f5910311022e564768525070209e43bd8b95097617f44cc494b84f21dea2abc5570d8e0e7429a81bd0d5e036c66e85f9133906f6056836f0bde06f2361c219150d18ee31d88808aaf1b1c2ab863b9c32406405280991295155e2ab88ec8bfb337c0988d148aaf2d44262872d1c02084413c8381177617ec2fe88810e5a38043a385250e5e1bcc0c28505180e46743918023021218ec4cf8e1b15de1a6c2b681210d86155a68accdf02a601d40bd472993b61ca2363c915126e1b1c4164bb3a3821dec74483550fa11b1e3638799176609cc52e8d1490ff115c43f4d1585060e045cac52311022e544c946c7976609cc14183730702462c4ef87330e561b1c134865f158e266486787f30a46137474584bf0a0a21e2682c02d1d911b1e56a88810d8e23b2677c3730cbe442434b4ce584f21fc25d9cbb310592ede2918359238214d41798e890c9212fc60e8e6110452ece141839d05f92e862528cb4972b12f43bd475f91fa413444644a78ce628a43af84a6971b1cac3cd4a8b8a0a0d5c553478f96a2221c744477b8a0a3392338c5c70f1d0dfe292837f06b2140c5458e750b0243ac2b6872d0b8e38043a386390ce21dea5c5c0ad0bde)) (q (ReplayFast.packedGroup 6 0x82401a883b202a25e44d4838306c212ec25e84c1135e263403c8bc1062601e4044822502fe056418c8960844b044c5d28df507ba1afc3784035910e00d480a896f0706244c1128957063e446a01ac527095e029c34d9015006a0dc41c183b18512434a1b8d17122d6290c4ee80791ec619ac05b8ca11a79082606f801d803a20b2049d1050006277200ec03504e600d41b9801d0a4e024c191832911da220454f904282af2ef444440f782ae23d2049c565003901ae8b5899915ba2ef200ec03506e600740358c39112a211c14582090126413445386f706460ca436f87e301ed0b96508879b10a10b7e80a896a8557214c47e88d7169238520dac5030a0a21520abc4bd11e104e680a8818806b405401a896a823f04b41b882a7063e43fa070c2df000e0b3201acce7073a007429a803509760aac0da838305ca3d8c1d8813508c604e428a80e101c6340c03d815700b601640be8a270d5a24b408f43b18706149c8e08b510fb61fd482e85b705120e94396872f1c0a1bcc0d4919d016e022c2d842e5933220ec1d88bb6836b06d4155cb09187208264238bd7112906ee3248f88806b2d4401a91c1036a0ec476841b598721f9201ac12515ba0a54697401d806a0c8c4b581bb0a4e00740da8273006a0c7c1898383041212ec15587f506aa0e8c366872f027a1bcc0bd8113112d0aae00e81b504d209cc56a81b504e621c40dd42098706149c2a782090fa20a245d942098a4e0e0c2a7826912fa153c29e89c10ef20d5439a8a09109906ee00e81b504d209cc01a8323062630e46b08656836b339c0da81bb006a0c8c189896b0a4e12ec5a891890d9a1cbc09e86f302f6044c6fa8880836b00d41918313187206d20ddc01d006a0c8c29a8983037600d41918313041106ee00e8035064630e43ee82ab19ce06ea155c4cb18f906ee01a832318720c4c29281ba824b30e445a401d806a0c7c191831318722664092837304e6007425d81b5090e04d4881865f0a2e05ec248848f14a615fc23382e502c60cf484782aa890f12f45de916b050e255a0dac8470a0a195a00ec27306462664291831f062606d400e8487100e0e1c0a28995046d121e29183830a9e21ac23fc523028a462c366401d8cbe04d4238868906460ad43ee8c8518fa300c59b816f003a307c0838121090e1e942aa43b388fe10e20dac52303760ecc0da853d0ee238143e189468767148c1c1858b07660c9c2a78733171a21a20ddc7dd1ac214f43bc8735064e16e2092c03506460c7c1898c39133204945028aab0cae06ec4b54657908e1f944538ac9112916e644891730fbd162e1c185230f86051470282370d9a1cb4280835515221fc21d9c29505121faa1d8c29517f50826699896b0a4e14f43bc87350706270454887f68377148c0dd880d0fee07160a286cc83772a448898954824b26640928131897a264a092cd330a46049429e87710ef2381439a87c3128e1d7c1c185b911b104963ee88bb0a7a1de439a875f114d00d661c8535006a06040c18125026206ec1d8868306e60b340e28157114a077c2ac85a51dfe3b520ddc035030604b40988e13030233345a58c9503760ecc10487668acb220456e896a89a3395c0ef85a508550ece1cb815907662baa1d8d0f90d590ca635183b085b7460c25e90ad12ad0b361538b7b05c22e920e2c16314c2018c66f4035806a07145c484d10b861fcc8ca41c5806a0e5c1538b7b038a1a0c1b982e1174a162c32c8dfd054e2dec1708ba521a21b6c1cb85350d9e394c0e986b1169632540fec1f118e507161cb80351bfa14d43598b4b192a080c6444035a1f228b40fe89ab059a05a409e84bb145a2e242688157187243e40fe8273006a43d431685c10b4a1d6413791611e9100d676a90071886077c2ac81c5006a458458e91c11022195c3f042cda1f228b40fe89ab02f204c487c8a2d03fa2e242688373059a18b47a487590b4a0ca48c885c0859b3b5480382db1dfe0b3472b8f290aba138c270856483fb14d43568b4b192a07f40bc81f1041231cc3b3c76719ad07f6098820903fa335c7a48c60945b14d487c868118720a9c5bd8bd906e60b845d2858b0db6434432c8a8d072e1b3c72981d314590b860c782e097b314d43568b4b192a2f6409a84d703e208246398cd703a643d42e04bd997b212ec61c88870a6a1ab464487dd0a4e14f488d87708ebf1d7c1934a619daa401c031816303be00447b548979bea1f6a3afc897063208ec4b040cd95f2053c0a48a61019a0e6c03a875e9a832be40a78149019a34f654e80fa98730e6c61c82a702a2299418f8b7b1d86074c823860d209613ac0678ba502f204443fd802f1e420b8a621ced5200e294c72b890292b328a44ac407789a201dc0bf4c398736411c5c44aeb933214d48b58bbd097a0e142828c1d15d623c25fdc2890fe92e264cc8a4785d22552520c21718c528ee0008c23094a329a1bfcae106fe288c3964081830e14f43b88e05071e39fc4fa89dd220a171c2c9866d09461d4c3b58081086119fe33f892c91b3203c14588d8932b14144394227844e2742488c1130e7123ee856886891a7219439c88d2811308740638435013a0222302c5410c0922ce14c828b11f1229666f900690ff1c1c79747ab87ee36f23c7c1ad03623b247f8476f9fe200dc581459f8fe6330a2ccc26f04d6) (ReplayFast.packedGroup 6 0x20844c241bb823e0ad407b81d7000624541c5801d014a125c29a8237027a051412c812d1f0221aa08fc2b501ee075c00e8003014a06ec08f41d789fe221a0ddc49719ce055a08fc2b50646000c48a838b003a02948b682370fb6051409680c3023e202207bc2b50006077407b801d04e6211a07bc01d04e625f415a8003014a125c00e827302ae03dc48a85230a7a1de439a81bb098a21ba0ddc01d04e6213a07bc003003a09cc56a82b5014a24541c580f707220a9c24b81570646148c0c8c2390a7903de24b815715aa08dc0a2886a803b0ad400180a5092e077448a80f7230628443bc8735112a131445382b50006029424b81dd01ee460c50887730de614140c88895235e044c00e853506ce0c8c12c81bb054e0e443e2863d22f23f8c18441bb856a000c052849703ba03dc13d4191856a000c052849703ba03dc8c18a110ef21cd448a81bb098a229c15a8003014a125c0ee80f72306141448a889905a903de00e8505056a000c0528523092e24541c5821901ee064425d84bf097a26a44c2824722d60c8c414419181ee0ad413440f784320ad400189150322029424b80f7053a075c4b5429d83220ad400180a5092e03dc17287730de624541c58505046e04f410c801d0a6a096408990bf11dd086615a8003014a04c415a821904d3141400180a514221dcc37991af022614d424b801d122a0e2c11b813d04b21de439a84c512d5096619182d684330ad400189150a0a0644052849701ee086444c85bb11bd086615a8003014a125c07b8209122a0e2c0c882e50ee2086424b80f70a46236c3bd828511d5086618f82a707223e62104c2b50006029448a838b0a0a08dc0a288d480d72d5c7ff401d856a000c0528523092e07740359183003a2252035c50503220ad400180a5092e2454104806b15d6086440c4209856a000c48a80a50a0a09a4104831f054e0962134c2b50006029424b81dd04d209ee8c1833f142101ae282819100d645b2134c2b5000624540528505092e14d41348c1d071608dc0a2880884d31414098916c84b30e441b084970a6a09a460e827b04b109a650882399f321dc2104c49701ee45b43fa41bb856a049600181dd1129000e0018124836b007407fc4bb097e23142c288ae803b41143f24003800604d41048383003a03fc0da831f0472140c144823b1c3612ec0dd4239896e281444641b5803a08240018a05036a2224435831908fd06d616f801d0412000c50281350996118c446850310d60c6453f858081ff00740018a0510a500760da8209003a000c1c183b101fe1cb456f8570836b08240018a05047212dc18f81b4847308e446b90ad11e908e6104801d1ec608e407fc5050706149c1d8872d0e5e381437981a9233a02dc04580ff00ea01c4044801884730ad4001826908c6132c10483570a0a0e0c502852708e208e42a181a9053a12bc392429d800609a447e42398a0a1bfc69588fc8413000c502901510e6000c5029015041212dc1e282390a4e0dc42338003096e40541548a05078a0c7c3b98e090d16192414e4371a02a12dc4bc42098006281480a8873056a405429380030a0a082446f837112f2121c2aa858b0a79155646f83610a0a149c23887710ee638143798554890f0d84282852709760f6e29e87730de638240ca868d011608bc2e990f286e340541b842098a0a0ad480a8527000604d423884cb08c609a4154820907b60ea453f868a87531ed43df8e050752121a104c2690411119e2d8853c836b06d45a883830a4e0ad409a84710cae14f425d8f890c9223f434584af08ce1ed232bc1b516a20e0c29387710ee63814379854303521c9447e45b9897633742c288728b6312ec2c5c58519b915965638cdc8aab06540c98095011e0f6c1dec1a9034e012c1de446788ce2b6a257c1350de61bec39787c123122fa418981ba890f069c233ce050ff90f6e1c3894686e314d467742df8006087e13484b7171104fe25f88788187060c0bc84bb230d000e00181fb003900d6281850111e5000e4768c39116a000c10f80c3006a00740ab8f63027e0f6a061c21f110a000c10f80c307060d542938501158227043b88313169e446c43540c3806a030c439421f86e20b7c1c18361043e255c153831f072e3e643968328843f000c16f821f00690dc616f838306c2000c01a824d05fa12f410f8cd106530a241d2421f87060d842828187049a01dc378872d236e41948638223043e02dc54189dd05da3e3a17ecadd0a0a149c671853c85bf00d400180c312d504fe2f5821f0112032c5ca801881870dcc19183288007000c44040778a0a2b741c1813e80070b7c12682b50006269c56e85050706149c14891c5180e1cb43978e050de6150c0d491b70096041c04a808f0242030c36b86e080070b7c01a83730d06000c17e84bd0daa26b41b8895f054e0c7c0ac82cd00ee439a1b8cadd0a0a0e0c1aa824d027e1cb418c906485fb14141c183550a4e14f44e0877106262d3c88d895e8007093456e83830a0a149c14891c5180e1cb4397811b022e381437985430352000c8db4035806a23b2112cd2507ad00d60928035110e0894446901510e60d8c68d4225806a089480a888706c2149c29e87730de6382434689db05f9089644380350412149c29e83610ee20e0c2a78313169e446c4b04209a02a25e201ac1251102))))) (q (q (q (ReplayFast.packedGroup 6 0x291c2e98151018509ee1398505048e096400188cf06ba237c14a91a884e7214c12cc24700ce148c0968259218222048218453133e09a65ad897e84b3091c0338523019a04b412c8453110241145eb84bb12c608cc2c285eb12f10966123852320860964281849510e5096603382470a46410c439852320860334096838514d2223439985eb0e5608cc09f84dc848f0334416423389ae1b92033c0cd025a14d4033900914b6067478d812f004a1aa419a83330342418447484d71a61019e11983950a6a019c523423384660ba42918497019a04b429a824702a2412c358859f185a135c666849f094232d400085ad1e5d091e404895307a62352119c23305d20334096853510ce05443068c9309d61ac42cf84d721da04cc3fd888b10e6036c5f8885884730a4c1774233872a0ba429a806710d5086625f882283fb39a487641fb988a373c24f8db883d30e044a5419f897e262a066c12d000607a40cf8999025a000c0f480cd03ba15bc48a895514521f1c0fd881d11d907ee0c2888083d31454306904b0f72054427680c516d2324c5ac80191cd201d48a3419f8a66054c265846309623b740f48b1521c5033628a862b15f20334044819f09da053c0a48f4302d22a741e6844d007d07a62318a3c83930d4c092419f8c562be404484eb029e05243c4412d932607ec09680030a6a1474095802503d208642998a492092054c823905322920ccc1be819f015e017c02a80610d5a07f425d82c1096a15642d081c919ae27945a541fd8a6a1ab4280896b0a4a000c76b89c103fa2d2a10cc1e9025a00940ee8999097a1b144cf41e9825a07ec0f48999149225ac09681fb03d22664823837d20a64124524812b1c8602847a18ced024602bc01281dd0a4a14041a98233097608644e08e89062a0a3c46b423380c20de4001915b096a0c4c33587470f9e1cd41d081a1224e433a10cc1fb105907a66768113004a07a4416896b21822a7c23084bd0a4a140429c87730eb611f43248d230ba6245417c899c83d312f401281dd0a4a14041c28353105a0f2c7444025825600940a48ad31e8500961cd87fb0362048c01284eb03d108263278ce083f715bc09641bb8006233a096c219149207ec0dd812d0412259210cc1bb025a18ec4c7813110f908265eb88f0825b06ec096883083f722140ddc12d110206ec0fd910f0de61dcc3cd8999149225aa0fdc1fb0006292449441fb8006200c49a8525000612f482288cc83772204280812d0376075e08e831b15c506ee00181bb17ae23320ddc003100906de1c28357030a1dc43b987791c021bcc39a8747032a28d486982ed18d904b60968992836b28a46fc8a6c825b03dc0ee8881221e1bcc3b9879b025a29244cc412d83ba443c379872f06ba25ac1c2831b074504a613c8125862a302a033c32100cd047e5148952821304743e386f30eb6415c7d1847b085e022c1dd844681ff12f43ae40f7819a3502061c1b10ede1e3a04bc0890d92032c54e9005003101ae4358145094d00d68568948803b286c2ed808080070074502806b006a007415a8003014a148c0ee89151aee025c462884706c6030c07b88a7070209e407f8e8881ef0ad409a832318de22bc25f81088187148c0da406b803a28140358505006a0ad400181dd108d01ae00e865f006a0ad409a8003014a077403584bb097e12441e388ae80d7025c15a80350006029429181dd122a14f43bc873500d613144534097856a00d4092406b856a000c0ee8035003a24544c382d4806b00d404b8aab00d5025e502801c80d70ad400180a5012e01ac01a8915003a125c061899f0b72091c44040c3856a000c0528097097e00d448a838b003a04d4238852301ee04b204bc01d140a025c2828503006a220a04bc01d140a0ad400180a50a4614f43bc87350ee61bcc48a838b046e050483680c1017e01ac01a801d08e2025c15a884f0552064c5008194812f13144b6406b806a0ad400189150716007409a80a5092e077452d83670646025c25d8aab00d6030c0be8071025246c487f406b806a007415a8a5b0006029404b8aab097e12ec1b38915071604d42388523023e3f14324812d00d622343ed91b90dfa3ffa096c8fd10a60d941d48e14823f296c55584bf0976047c440806b871611c4291806b06c220ec41183a90d1a174c1df411f897e0aac07bc8e50c922bb204bc01d14b600d4555832306ce00740018915071604d411b813d19820cf41d74035856a000c48a801d014a12dc01a80f7012e12fc08f812d098a1cb470287c3158e253a096c4970ac9047e15a8003014a007425b90ad11ad03de00e8a05006a440c2e9865f06e6000c48a838b030e04d4282887310a60844262827906aa08cc3968723036e3cda04bc2b5003a281401a84b7000624541c58471014a148c836853d046e02fc3b887730ef2051470286f30e6a025c262886511a646dc04a83bc812f007450284b70412213201ac01d0a6a261c1918a39067a019a00ec2b50006077400e803519ce211a01ac035023e0ad400180f7003a02940fd8885111a214c68f8872806b047c07b82b5000602942918497122a00d4096917b097a45ac04b89a8806b00d44b88d2d0ced04b615a8003122a029408f85230a7a45b43bc88190e6a13143fa411f803a0ad400180a5092e0c8c08f81bb0976055c25f84bd025a) (q (ReplayFast.packedGroup 6 0x395488740ff913e22e445e884701fe2312084c841115a22c207fc11d01fd01ae00490c100120db40018109036e037c04987af00d5024e2938ad50a7a1dcc379910f0126269a035c88500d622220dbc0df032b24fc049886082132b54004836d00ce000c44f88b9117a2304423851b08c204242f48a291136406c4504147871e41b42508a82820f0d6c0dc814681d314940ca4077897a269a004c00912d501be2818224801300244764045926e29c44c9400984e6041c004882d18ca1cb47028543051e08ec0378497008901be39e8998801309cc004800300de3194396807701d204bc26590ef0d7e39c4632872d1c0a38041aa852715fa2f3c48a40e984e601bc632872d1c0a150c09e8003001201dc70085270e661cac3a3866b01d212ec81e82730a4e0e0c632872d1c0a06a405b8543027a1ccc395835515fa002428e80031326267c48a85010a760de487b8aa712fe26746508abb0bd62544721801919d213ac09181110562199a074cac1132501de632872d1c0a1ccc3958e01133203a403b8a3f09ba114c4ce851912fd03a663287330e561e6c3968e050f86149c1c181a9016e150c09e87310e2238041aa8afd051e01dc3a38bbb09ba24e448c89570cd617dc0748d01039606e418d820a80df041c4164045851e0e0c02285db06aa319439682f30a4e01bc7008afd0e8e2eec1bf86390f4d06561c289c0832728a43248fae828f0c5c162412b866644ba090cf170621046e0ba8cf6820f002407ec9b7066e25ec091812b0156285428e806701fa2324694810500e23fbc06e40fd950e16f407e4009801225aa066c5b50b1d002600480cd04e62b7408387f4801309cc0668527001202dc1c181a91c0a1cb41ab8328820f033400482730a4e02dc1c181a90dfe1bcc6fa81130a0a40cc25d8e050e5a419c1899177020e046c09081bb1826443c53688fd11e2235c08b878a8243041c1c183570a4e02dc0d48e050e5a0e9438187190a0a45d447c88cb0c3a097208dc4c51229041e29380b7070606a437f86f31bea044c2829033097638143969067062645dc06381070a0a1bcc8ce808b1bea044c00188cd221e29b44738f59079a006408b88d6820f0e0c1ab8527016e06a4702872d074a419c37f86f31bea14148ce808b0e0a061408382230236048415c83308243000c4a085eb1621046e4f3899c8233025c08bc14b1925041e2828398819b002412c80b710a6149c1c181a91c0a084a04ac07918d500763e386ff0ee601dc29e400992d6019c0048881003a224c56e87f4803b2204004801d15ba20b200ec88117ae019c3f28009801225aa005c4bf0039002600482731102141448a85bb000624dc00588ec8013002413988810a0a149c11986f30ee614f41ab86f11c0a150c7008383049a184406f80950a4e38140d48003126e051c476409589421d1a004c00912d5024e29385050a7a02143b88e05220a1dcc37985050e7246dc04a81071c0a024a004c99d001223b2025c18f01990026004804b04e6220428289e70e5e1bcc8ce808b07060a4460389cf08a2044c25d911512fd03061ab80c0822b067c4d640c18d9a128432a407f80f20f1c877842707ba39a2025c00904e6012c2828880809711c4293853d0ef21cd43b986f3070608dc81982470096000c4258df5233a008c083812100fe1df2004c00912d5023e7028e0100ef1dd4882400984e60a244408009037623c428281d680132204004811b022e064c48c800b80ee0d5c28283830a4e131413c8af50e5a301c0ca8e051c02046408a808f0a8606a434e84a10182002c7964077830e1aec03b419381be064c3968a9683270d5c1c185271c0a38042a1869d09420e0c2938e050352150c1268611028d01de53680770e59046e1ab85050706149c0c3877b0a9e14f43b887730de6064c0ca82b918d9045e1ab86110706149c06f910f023a1bc43798c071c0a1dcc13c854303521e6c0a340099102000c49c86110706149c06f81e90982002426282790e5a273c603845b1c0a045c08d87570a8606a402580bf0d6d00260f484bd0982141430883830a4e037c0db853f0012084e39683b08013381403b8008836f14141c185270ee21dcc0db8e050de6150c37681a883d3149c0f482fc838b0c540e241479c02012c0c3869f0d3a164c1098723028e0bd415186ee8427084c10a86dc80130e0c2938543001206a20a3c18705ea1c8c1508146851323b4139888104f60a244d383570a0a279c39786f313d60652144c383023a0a2460340098096116c3aa86d70dd6002213dc003126d09ce03388b484b3019c42342478706149c1a9831b138108ce28289eb233907f60838092825b0d0c457403f807e3e5c48140cfa106398a066c51509fa10d43c44067825a033403389992092033c26584630a66054c25885150b0e018406b83c71d21033e26584630a66054c258839b1d1e161c03080cf03f9030e0d8829f062a2cd2033c12d00ce296c80480cd0a6a009435687e91911019e03380cd025a091c12c82730186114c13d88ef0bd608cc472427b96b6238a061c2730a0a09640338523025a000c29f87710ee638043798e0904f6030c1ae91bf17c6044c0458a29053a274434585d311ae1924190910114961c3214ed0c111f9030e033825904e609ec86083950a0a148c29f87731c12033400188d113a2) (ReplayFast.packedGroup 6 0x51600187990a4620340a283190d99091e1b7831f05c2042415386db16f62c820fac2850a4e1f6c0fa883a83af245c0eb423b90921f9c54588c2846714043cd8461097a2b9a117ce6d001108966fb8008844720c410c8cb2843721cc4b78009221e1e6410cc6f31a29085657d82688427148c281853d16b60862106c89b15ba21620cfc70110d501de28185a722da067c5ad807684170acc41641fd8b4a0c320f6c729000107a6174880c83af086c40041cb97f22fdc24e8bf4837b0d4c18d8295073d066e7698f9b033506ee19a91b4835b0f847c98061035906be7a181ae836f17cc7b341979c121bcc1b289d1032e174c0458ee8832b0d743b98acd0ef1008e0118009015a34a2039cf430b99008e4bf800900e6085c0ca853500460da46318a1c804714940048073049a0654037850501be2674228853f0ee21dcc3bc8e050de61cd40db8aad0046288c833896a804744142828947233a37d401181fc836f00244d088b480e701bc0ca89150a0a01cc4ce41b3922a2b3c4ce41a9914e30344624195823600220acc31f0c01055e1a9827f2001046e2f78c5b019a155c056811b1cee06f40808105086a3f2208dc5ef18b603340568f6880df317c004402186b2140c29383d700de2acc010404b80961e22084c31f0599041e28382c681f7125c4dc40cf89761322066cb8b22cd01a624b8068814b06340d94067856a0292021c0a30d85002e26b83c7237e2f8c089808b01f62bb42be80ce801323b402180670016002406690c109ae16144cf40fb89ae2bb487684650cc503364ce804304e6149c1e9882d00ce002c03fc079137a0414041803f80f2135c1e3807f084e2c2c216400b92fe09cc021800b0a4e1b1c416400b92fe09cc02185050012002c2938067000600fc06680fb0f8e1bfc38787730a7a14fc205840d04f6041c189832112aa06e48828a4305ee0832083c38f0976149c0d481a7016e04f40be81270d9103ee1b086f31c1246dc117868c819b002400180fb04e60d8400480670006041c1898321019a25840dc887b18c2248c1d590ad21c226bc378871d0996118c39c82c5022629fa066c1b90199041e1db86a3037221ec6268c4f1246080c18b82051d6a2ccc4b08c59066e01d408b862d11923eaa07dc9410d4619446448277122903361b686a30d29010e00480fb00cd00fe7698f9b149607040e18e5d005200fc006855920f5002e13980cd0086019c23880030a6a002c08381b90d524554630410786c214142938933125e12141c783a8801709cc06683610a0a010c2938067000614d42e186a919ae16d44da893f0372002c63089ad099600a2066c00900ce296c43b804300ce000c29a80cd149607047cb81c31cba00a4006855909960f9435485de819b000c004806714b6010c06685c3020d033642f886310b60a3422880cc80870024139806700060db428b900d01f624dc2e181b912fe31642da804318ae0fe46298e711d29010e1c785050a4e12ec265853d046e27d44d68771028a12944af8c53064239c4021410794b606e44458879051a0f0a07dca5b1101019e03388ec814f0cdc7d540679326000c28080a70cca019c49b899f0c9e29c43da87bf1c0a1cac13985270a7e27740758c84814f0024860899d014e000c01c8751126d029e4ce806704e6149c1e9888080cf019c41640939f3639740c140678012393c033899280d71d2c0c140678126002403584bb00ce000c26084bd01f601e44de8105016e041c190811b1da6029c0dc8b33189607b4626410780f21d2c41040a790c2227c4a0893b0a4e029c22f81a906420e1c49340fb832a24c2049c0092182002472789930212055c13d806b0012000c28084c1012606542e78527111a222c24287b51c0a03ec190810681f701e46348795027a05340ac813b10d600cc1c3903b01f5065666d8878812701ac260810902ae09ec004897f032a024c0db8c6881270d6c1898321012625520dbd10f0de2381458c419584f6222c3a8800906da000c28d900c8213019c45c819504b2055c13d806b0012019c2608109036e117a0cac067117200241b68259030a055c13d806b00ce130446088af036e14940ca41b786b60c4c19088a1118e341a0cac35b1d6a31a444d815914560a7c4504157832a01ac004806702ae06dc4d184bf130a12ec16d808f06421bc44888820836f12f44cc419580d6019c8c14191908a12f442140ff918e03fa08dc05f09a101ae0048e4f00d6221c004806702360c841c887af066a22d42938190823701ac0048067023606540db88870376149c0c381070a7a38e43b98957103a24620ddc39306b6149c083853d1c721dc48708956820f0d6c334886b020e3904345419580ce01ac08d88870375046e0018847113e0d8446281b919ea03fe16488b880d70024860806a81270a7c0dc82c280d70024727806b01fe037c049888081ff01ac06f8003032901ae0048e4f00ce00241b6806b01fe358419081591d6a31a4460889b0dce22ba07fc00300ce002444f835b06da211c45c88c11142146c2928185023a0a7c515889b1d6a4034463828d0236304207ec981117901ae07e800900ce000c035888701fe149c0dd835b036e220429e8e390ee21dcc4d18e050de6382419787c30d1a255c4ed832118e906ee2938003128221841b183da836f149c443888d1352))) (q (q (ReplayFast.packedGroup 6 0x10c80a80690a0a01bc0338977026e2522037c0090006008401190150a6a425440d40698012000c0109015044a14d484a887480cf00240018021202a14d484a403586de2ac40a8831f14ca47b485d401d8012010c001802106de00d4037801d00ce1c043e3898080cf020400ec00900060084112806f006a140c021836f215a067c00e40358086019c01a8069017e01be00480030042405429a868102b101a600480430046000c0109015215a01a44a3835715ba0512034ca79069e056201ac0090006008480a82250a6a008c021852300d200d484a88a311520e2411d40358012000c01090150a6a008c0348067008642b44af9095006a10dc4074069804200240018217202a0dbc29a800b0d5e29ec53e88dc80cf002400180230056010c0109015044a01a40378849107e002c8d083851ac2019a037c0090006008430880430046089412690ad0bde0d340ac886d0faa297405c88fa80d300240018021202a089429a8069212a2122034c0090006008480a82250a6a010c85690950d5e41e4436400b8d0602941234009926e008c098814700ee08940108009008600ac1b48523097e2aac03780690016446438087c70ee628a4109853f08ae2d6c2228115115e253c2f781908017263400586f11c0228a43d7896080d3010c0048369044a01a2098c13f0a0a04c40a382250b1201dc0048043005606544cf82150ee61de4379832f0e6a002c2c68cdc832b010c41d8195042504fe09f81470a6a1ab4112852d0fb504c603b8131008504de1c4867308ae27ca040c225108d01de01180770102008429a8009008604dc2828a110ee61bcc5f1808b0332010c09b8a110ee23804514877303520cbc52b89468353010c09b8a110ee2380451489608333392c1808fd0826f010c2918225026e010c1128626826f140c29e87711c0203a6514886a810304dc03b819903ba010c50887790e6a02041c281bc8103066407480770a0a010c50887730de646fc0898be301161de439a8e090042002410b81170a4a08942c4839703d2286c70a85d30c9219348808081079a06a479f912313c107a603b897883bb010c508819590320e140ca883a833301dc0e68225027e223414a89d280ef077403b80210012010c0f4850514221dcc3798be3011606620f4c009005619f40218225159600020eec021001227c403bc00906ee03a428b802100ee10f20e6c2250fb506662f98e4a81d308940108147110e03a4292853d0ee21dcc3bc8e010de61cd40cc835d00862f8c8878a29011625640048a1b065e174c51a8e4b128903a61128147110e06641ae8137039a0c6c07441cd844a086a0ccc225110a051c11286c5111906460c58397042e0da472583510162028c1568f3f08d200620a3c0090042050e10b9142827f08944394137804227c400440bf85d22282059ce0101f9026e10b8397164638fc0e982af0bc20912046c1d11c0501de2f685e5042e4432021c00900461e62010c915004200241b4804301be1e6417487af12a901a63d782e90cfa0004565806912ad010e010800906d2008c3cc87af03d10086112808d12d6037c00487990042077402187330e562bec292838d0e5a380434e869f0e5e1bcc1418077110214143bd8c0717c612ec24c81130116415c88a842f013617bc73b407781be01dc3cc408d804620b2034c219221d0086011802080cf06444df883c804322d448a882d00121e64112806900ce149c0c3802107162de405e86ff0e0a1f34541869f0cde19b42fd899f0a0645b424c8727085e02342f78af7027d023670486f301190076293801c80d3008403480b321821ffc106890a8167002403480670a4e00844cb91a1105a25ac57e8add010b0d4c4304069845e019e48a806700d20894443916d010a221c8b68b790dfe1bcc38287cd0a4e0e2c34f85fb017a2a0c2c98e09030e00243cc866d09321c9c4d48bbd011b270c70a89d1011a15b438d4085897a0212033c91500d20894004888700ce1e62042c799001101a603480090f3224545bc8e050ee201de3cd899280d301a400491c10f32019c3ff4069804217ac691864900121e640cc81130466264a033c38b215a149c4068c0104461f6c836823713ea39fc402813d0cd6095418e877b1031008601088b480870d4c4ef40218166000c48a80670042010c0348a5d026e26d403b888a80d32de470287710f36269a021c839004302cc48a909d122a0e2c15a80670006149c0108471026a2a142fc87cd210e1c1409e8143028227742b880b714ba04dc02191c1145e021422884bb0fb601a4191817f0b6e2af44124069800608840fa88188043000c11082b500d2019c48a8527215a2a142fc87c70f9a421c382872b027a050c4ee879b017e202c0a386771066021401086b5097620543cf87d8828f000c29a8e2f212a19643d190a9063902e61c78527030e140425e846113ea41b473f876b0cde02e42e540b3922a02cc84e899c81671ffc40180b310561e642fc80db0fde09f464140b3816620bc415850306be149c0c38a850bf228bc04287c70f921f3484389ed0942127c24d8e09028e175c2ea861f0e9e1a2c05f84310c961d4c0e6859c816720ac2938a850f9a1cac3cd80b32382002473688268167149c54287cd0bf2421c3e386f3030e021424d874f085e002428d85f30896022c0598be30fad) (ReplayFast.packedGroup 6 0x28a477e87c70f92246435e8721049d020604088ed0136218449d893f06ae14a45678a4111fd026e001899b0136028444489a30636027a050c99d148214a41a98acf1229027e284830481371354544408d878e2bdc347848a8103000c4cd80778d423b3c7ea8c2509aa01be2f583b916061e1c7f8406987060e943978e09008b01144cf406780722664130802080b316bc0678059080e100c6d44059881e468a027ccbf168e03cc642404396d6290a01ccce7001224da00ec5310ba1002601c8a5b001200840278af1008600747d481130cca393404585670a2637dc0cd88ed00b2269c4ab88310526176438a405983720d7c24b867d0c9e141c5388d1900461ef4394895f0e2e0a2c2ec8234803b231400e8960809f409401c40439f520e4c352900f02ea153201cc021001200e4021896b00ee013c02c8025092e03f445087c7039238241478a71112a39b445c4059901a019c3f2404f809e0164462896100cf14c41cd80c280b32b147e088a100d22252027c83b158a1f92021c009004200e47dd8a0b12d6267c02787e50a5201645388043117101661c283530f6a1f0470087350d3e17dc02c8895051e0c6c1d0404f80420024505899f1f7620b40338043009e2b843978e090089013e14a804e80cf0e5c0468a18808713540978513008501660c483750df2027c04d40439ffa016427591448073002401c806712d60094040835f0085019e01c802100de02844b0883b00ce26d2050c009158a01dc040c8a10fca019c460407786a6010e295804280df00e4010800912f2251c562829f114e0c5c8ae4043838a255201cc0210012010c01c86890d561994104899280870e5c7dd8513201204bc26a819d1e361aac19b854909d6123476d85830cc638f4883403980423eec45a806f0042002402189b5107201dc47c8039051e454a03bc397042e28640e8827506361cb4548404380de008403b806f0086390c050404380de008428980090102010a050c6ab222220ea040c38306a60024416829b074a1cb488d808f02ea31f2021cced074e1aac33288fd008608f4607407786a600241cb821714320744416838305362c4c1d2406f92f225d46fb88df00721d42027c89511e20e0c327804e80d30a3c0e4406785360722021c385134900ae1c28aa28013008481a8009126d008e85b868a801300ac01180091f7617f2015c02b008637dc00480231f7601a4097806705063392015c0090056008c03481130a62118433a84bb1ff901a628985310f062f241d340678392255a011c003123e00ac3448009092e008c1ce86ad00ce0a0c034867d006a35e2034c283073a1a2435682b5209601a47368f1b1d82057402a915516b901a60018283073a1a2435682b517c100ae0378923001201dc5788fbb00de00ac034890b06a6328c092890480ef000c48f806f801200847dd802b00860a0c03781c912c101be14180091f76125c33e853119da4024721905900d2048c3b280af014212240a781af00be018402a806f05e2170c2a9894e80df0b2c67640698d421d32021c02100123eec24b867d15e2010a015c7ff00ce00ac505883a805700ac03380091f7620340e48285107100ae004806715e22062004c8b5005600244168aa9122900ae0158a5b132600240158a5b105a0ad4344866501b2193c1598bdc8057229c01180090d120ad401584d50a2604bc7fe84eb1db6295402180599e3606740978117015e05540bd805915e500ae03488191216108c485800900562062034c0091cda206415a86890cca2f4448580bd1829010e07d8000805702f415a802a8047008c0018497204a30aa01ac00312b900ae344802a8043000c4cd40098012248c0218003123e002601088c5001200d441d80218042010e50580690086248a034c00900860d4c2948acf1369010e48a80090042010c46085e90f9e1cd40ab4043806a14ac0c383791f2a022c1c0835310720a1454287c70f9e1cd43db80431bee1fd201ac0bd20b500860018009117e0d4c2958afd00cd002600480352182248c00480352182008445b836b0d4e3e441c6818703ae37dc4b0829f034a43244774035801201a401a8923001201a401a88c500d2002401a8df70a5220ec05e89b5047223f201ac51d006a3c92034c003123e000c6fb88bf000614a403380bd136208e447b4067800620da004c0090046282c4bc40438e2608c2004cdf70342036406d800917da058440940358d4a283a015cbd10cca2fba011c00312cd008600189b2803b0c5c5ea40098972241a001c0210012000c00e8b010012000c0108217004600ac00e839b006a010c291836f00d20e14033850306b201bc55380770e021f1c08f407780ce140c0348359070a010c291806f154e0894445406f80ce0024021800306de008403b806f14521c043e3407780460732033c069070a010c033850506ae01dc0408a290ce61f1c3e789f30de61cd48ce80f107490206033806900ee10dc00480030042085c011802b003a0e6c01a895e80ef01a4033804300de28a43e78735063228d2037c0090006008410b8023005600741cd80351011019e1128067111901a6004804300424054034850300de01dc1c48673037e27ca03bc0090006008480a8217004600ac00e839b006a250a037c0090042008c09c40698012000c0108217004600ac00e839b006a)) (q (ReplayFast.packedGroup 6 0x6c41d78b051ffa1ab2104c39b0f0a00820d9c2090365026e1e68f7f0872026c3fa42099a222df41fb8d7a840734e45b683f71a6d0666215819912fd04a609483ce83eb10a4481897e83df021c1a341eb98f6186464141b59602335400e41a5893e32c20aacf7f2375032e3058eeb08661202034c3692242130c2ba80ca801307ac0044003926e06944d4800302aa1da2001c93713520d7c001800917a206d44ab8fbb08d60a540344155977e000a004c9371352000c35389fb08d600247f087688013037c00488850a161a9c0fa86ff0de605540f741f58f86285c4ab41ef97c640c404588f10a1e2c6a0f5c937034b193c4cf419d8d4e30920a9c93f136a193c4d340358cd600d40a98533211a12d20cdc0df00cd025619982708113085c0218393202a3f94850807501f2262200dc089042e075c35383930086135467d8ee1012a006c03c91a5170e032e40b89fc80370e4c0eb86a70112085c8108369202a010c67d8ee10cfa135428684450b860004071801b06a2191415b863f018e032c665409590fe18a2044cee10726022419b83af043a0d140eb86a7202a13540c98095023f01c408f40958052040c065825f012a170c74a4199833206740cd81a5172d038e7d8895e81134054044850d03ae1a9c1c9902109aa025c0c9848f031a11140f580e30cc62ce468e8e3d075a04dc13841eb938e3cac2498545087102261c9808903d633fc73441eb8112040c0658e6883d33364064c0c90c2e18546af41d787260edc1da8335156e025c2a684eb02de05d408841d38e0e0f8a0e1cc5516660fdc62941bf806e04120d4c55d23b9010e0ee80430f5e18447c081bf0726008481081e103ae0cdc1b48c3503a60c0c33c855d0ac616fc0e187a9024606a436c8119057a35ac30f8d7082331d2467c404383ae06fc0108fa10cd6046419083b70f423ecc4608043134d078638f8f2083bb2efc01041d79f02075c727886083af00847d08f81113e06fc3358f8100420e4c81081d70606077452187c71c122a0c05b826b066e04c449f8e23128107767c081dd042e233a0eec1bf03ae0c0c1c9826b016e19ac54141d780420e4c8108fa1037e3e0471a87a1113a233c49f866b14861e5c4a041d189b234a403c8137020507366b386151ad107262888020805f0704769802f0209071638f8ee2837f0c8404741bd927e06e447c415d82ba184c30a86191bd906ce6be8d8107e22e020d7c5bf1406170a0d4cd890352365c30f8d92835336240d486191b2106a630a8d88834b06741fa8baa833f3154594915916c106760cc819b08160fcc5cc419b881e10343d541998cb62f0c20883fb1b65065620c8f508327138c79141919fd62ce20c7cee1000a0f3a0c4c4831c5d058624e849f189105766f98def0c3e377a0abcfeb0c1643320aac4e5185d05460408bd0829f1394618414995fe40aa0a3c50f1e9e3ff20a2c52f099e1e3209fc54d0eda151a064cd730c463772062ca63018a442c0a484f714c6032434b413987063ee455f40e1854e03847fa413781f201aa07ad09f19e2077a023c5590abd01067398604803f03d4190834b0726007c1368e5b00be41a42d286cf13f2276200fc39306720ed400f80f50642011c0f080410c5a1b8a020c5c3008229aa00fc0f50642011c19c81310b86007c0f086e2803f0ce402381310b86006c1a5839304da262c07a8047067204c42e18321031a063c02f8e570032007c01b855082631a9c7d640f587260ce41d7404786720e4c1d7818d031e16dc19080471192032c00f86cf006e27dc07a81de808f0c8c0c6818f0b6e011c00c805f13ee29bc36989e3139207bc4e640078692001c16e412f80722662094c5790afe18da092d1791dc5048e35c86d90c3a18946f5411f82d614da08bcfdd2301045605685ef089103fe2108e9881f7297c10281eb03ee080c64e8c6718a2323c59d40ef998a127c655400380060cb2020c003008102f6001845c81730e1427c40a586663a92050c0031855026e5af822b045a2f2a047c3971502025a040c02100ef266404080771f763e8404d808f030a08a47d08fbb014214a47d08355014a04a40e48291124102967d08fbb070a257c05c8904814314a41c2835511fe24fc4938279042217e45428a2b18161f2c175825a8137020403b8fbb1f42023c11f89371f4214c47dd83551ffa12ec05081290136248a050c96119fa255a047c35510c221ac094885880ef02040508881014a22d403b893705d214ac1c18955133a2384396872f1c0a380404786f3157e069c521901d221e02dc09e866b094a17dc4c98d0109aa3ccc65440a581420e14052889f113614a403b88c101732a1405e87ce814b020405080770a560d540d940a181022204052893706aa088405088c501720c6c07f40b98a16135428680ef09d6025c08b81271142064c24740a181f602e405089a9013e243488740fb89aa143407784eb01f6046405040fb8a560e0c285891315ae38143978abf034e419c05b813d0626147a052c93701f602e405240fb89aa143407784eb133e142c56b872f152d03c60308f5e819f104c5478000818701e42e140bf8a1e284a05ec73514e5020604080bd0c221aac14b8c88817b23b45c5899c817338e44c940a586a623144918c87135102864628a9312c1026e0c28353070a0c5414f86730392) (ReplayFast.packedGroup 6 0x9ac287811b153a13dc8158f51167209b4317888f18fe31f411a8c78813f00140728099005600840b5817702e23cc410981491ea2027c09280b280fb26647a8867d019d0016010850f02e205dc01580e500f2008404c8c250d4201f40c98f5b025a0c7c308816b000a266433e8001019e1ca44dc841b052a0bfa096c665016702cc45c407d82ee008404c8193184a1a84072802b02d605c420b82771332033c33e850f063e2954583807c81cb00840bb85f4813300840b5817702e202640728f5504be098483140e581320394015802102d605dc0b88445025a29ac6048cc5027e032c45e80ef04f63b94000413f825a22e423b847519a6116464e40b387aa11e204cc0210e7601e4072802b013200840b5817702e226640c880cf082e064c0008313027e1384298848d161e02cc18f9051108e22e44dd889e8167266439489b9152202cc396419182ee09f433e8191063e3cf407286f51d2906460bb842501cb00840b581770b86106c0c987370183266406781a91e2d01f62358cc9034a30a2015c07d01ca170c015803101ca01f40c8892502ee05ac03e82851ea203940c88999019e068c71680990626030414280e50cb9030606d810f0f02242442b891b0182287a015c02b050a01f40bb8f51013d0a1603e802102d605dc0a4409f813e32ac662822519390946128823d049e32da128cc9b031632620f0c14d19710396072802b80fa02140b5817700563d4412e80ce81cb01f40428f51004205ac0bb8171005603bc067809f00623ff4275867d017306a42a6831f079e1a840f08f2a805702140158972813f027c11a824f192d027e6548229193502160108177178900ae0108177178a266403e8099062605dc295816b1ea2033c335867d0caa00ac18f808480fb0264010816b02ee05c4189807904f22664295809f184a1a840c9826b0b6e01f44b58251133e0d6439f86cd00561cb42508e05196e2ae407280b91101094641d83830a56061c1ac873f0d9a00ac875872f0fb6128c337866d0a16094438587270ada171c38d409f8132027c4378177013201e413c882d013e222c14d8383133214ac18983270e5a38147008aa5050e400a04fc96b02e205dc0108279133205ac1898285013d0a1e2508c7c850b0d5c2958655018243ac33580cf083632dc30c827a813f0c4c14382091322254c04f831f126d09f620b841b15b109ee66284a1184d09e639d802084ef14bc20b8193096109d613787e8837306e449542739a1e34341128d08829314bc0c98a59029109b6464841e832300840bb807100ea01e40b5817104d9051e0c8814684db3ff42758ecd04d22a74135d1811c660c92134c54d1ffa13ac287814716721a3c2478fea819714bc0658fce84c735246a882251ac5047e6a382351a850266010806702e2144c1d383350f0605dc04c8193023d09860b8817702d6008412f853103620e6c86b8f5484bf14c40d8833d1eaa01d449e8193022103be0778c2684bb06a449641c5838a3a5212dcf27180909662da897e84ab10244bf424f880a25fa036c06d12fd091e22a897e848b100c4bf423d880225fa11dc40d12fd08e61fe897e846f0fec4bf423587f225fa119c3f712fd08c61fa897e845f0fcc4bf422d87e225fa114c3ef12fd08961f6897e84470fac4bf421d882225fa0e6c40f12fd062e205897e80ef0e7403b404b8996012a0b0c161039903de07b818a81631c1c05841199a2604620a4c4cf0291014e2cd805281c30c7c070421b873a020210cc0f91a090856767802084273f5401040078676001a07fc57901fd03160628020842307248d640c18a5203020e7c00d1449014e02983d9039d08367a885e300b10826269819321d9032e286852f007a118c70585ad091a0f8c00680ca829b0ffc4bf404b88c612ac776814d009505860b08c47094a379a067c0cf0e89080e10b836907260d420e6cc411b7a12846e2412382461b6410181cc831f143c0c742038db2186430f8d6e83e70a5414c8281121107b618681eb8f0224720e9c08112e906de0f9897e8317364c6c3861d1a75043e087818b03d506267f28021151206240db41c38842170a0dac99d0bf224520d7c1af00b106ce320897e802b005c00a80dc80b30164216897e81ef06cc07b8d388367189430d8d8a83171894455415b8c3e188463d410f98fe29dc65c40f78c3234fa068c8df0d4a23f2058cf331e5e09aa057c0ff04c502863948834804b14c4010401d803a110c012809b9d760082012c02512fe013e26c8020803b013c329801d0141013e012897f07922c0c01ac765004100961cd8025006a143c298908d1d7500d60578025073600d48a08000804b00841cd80f70136009405782090a62143c75d801d09aa06c42a5816d0d4203444168b25016219945928e45009e070c15e893681a3143c298854b0d423aec1cd81b102da03dc823899909aa11cc00e80af07d207b4592803721ba04940fa40af87d20e6c057409b81360082057d047146d026e287853101360e6c8a58eba81370084298850f0a9600841f4820901a2074c37481b30c5e11141cd818b0a62143c75d81b11dea06d404d87831e12043c057409b8366080c1f480f70136266433e90c5164a1ca45c2409b873606c407b818b02b612a401b8b250135074e06883e90736253475581ad03a618c429983370bd6)))) (q (q (ReplayFast.packedGroup 6 0x2be21381990af202ba073c337066642841388e6f1501038607380e1167608f45a140e1839a327412280e0825b2f4433281e6824f3ed47a38f931a01047e08f822304662e4a08fcb9d048a367208ed0f505c645e42e040ed84722cfa073c0e1167d02e612880b88127024c0738c9d044632aa073c23d0462325a049cca7193208a465c404b8bde1a9c0568ff1156d00f6131811f0452093c6a7403986663c52013c1fb0c06128424e8c3e803b0aec60c400b8106035c00e80d48013036406d87811229000e00181e30042000c09680df0f421a9c1918005007203640058fc100123e7c0a240098cca002407340038042000c3d08155004d00a671d83ce804f00841c990211bfa19940018e350f42001c08e8c91012607dc62e4003833600841c98dfd000e00140018369042e1d8403481430a5e13d4014803d02f6009c54d403d86d2085c1c984f502ce45a425990db0c86281c00f82028053000c01083930ec20552001c00500420e4c8108dfd000e00f40bd8003005203b4273871f225a1b04093852f0095049e01090211bfa050c0ce81c481db14347058b07028613ac3538548800700f40028021072640846fe86650006001c09680df168e039c076908f1d722f1a01ec005033600841c990211bfa037c0b38171007a19945a380e701da3af45e3403d82ce00140108393204237f40038127026604c40a1852f007a17145038ec714ea05ac073417180420e4c00380030262055677081438cfa05c4000413187261a9c0988f9f066e266433e80b1019d000e01090211bfa0a64001411d8532054a003c04f0042001c08e87a1099e1ecc0aa8001028605c614c80e28287037c09787af07220cd41b4830906161ddc0b6814282ab001c08e87a1099e19f43d783691165050e06f8b2513fe43140fa411d899e001c26a817706460c840a28393053201b48108665168e000e001815281c332e412a8c988017037c59290c313fd001e0058021099e050c00580df0042133c0cd800702e204b459289ff21ba3b241b7811d01c203620a1c31f0239002e01084d5000e05c4005806d168d002e0c3829505320a2c46f8fc112e9001e01080df099e13540b8812d000e22cc3f4811d00160c7c0a191791dc606940b4815505b23b520aac2a701be3e1c4e591611639050e153831f16f6037c341837305c204247c38aae801741443328ee30d421a643488636800f135400386651f82050c0f9400789aa05c400381f31f8245e4771800b063e0dbc15381551dc60782005d17903b62a6a003c4cf09aa002c8bc819102de05a400381590239002e005811c8323133c08e8159152a1a1433c417181be05cc0b68177004213542678191000e05c40d1848322f23b8c0d2836f03c2243c1a081ac83c3143c0f985ef17a6150430741ad84ca04720d2c0df0fd204747908a948347037c17182a515ca2d540d1833306de1b2a0d1cff50239064601084d5025a037c0b88665030e06447168bdc832303ac65f4187852a2f420b8c02101be05c40f98fc10fd105c6010819b099e04b406f817113de38b45e6417181be0ddc48783970239045e7108116827f3a9c65f412d827e00847dd812d02c2133c0b6910b02e104b60b0812d00423eec298813f099e42341ca817082c317d4010412d804205843d0812d099e39220b8c67d123a000414189b882d714342318fcf03de13f20b0c13f03c50516140891c827f00841cd90471f76047429887650736411c298813f035a170c4598e35000a42340cc413f8736008409f819d0f421a9c6fe8651000a2914332806d00122d1a09fc0210736411c096cfbb023b19f400082951371046e08d8b73046e353208dc22f04762dc208bc7770619039600683ce81973b8465b8cc5013e08c465440b9993a078466240b382ee05b408b409f9ea22b0c08140859986329411e8223010a335a04cca531ea613ec3b140398a2600e47e58998810b178c65a4077899e01da002c16b00420014190910b064600ac0ce8085013224fc4d688c112be038c17d4099804200ac6128085005601e4002832302e200840b5832102ee0c4c35289991a420264174892681333ea4885809f108e1f9445088c5053219cc14f8efd1aca30ec45c849f0132354a04fcfa917aa21ac4b08e39019e255c04cc4171e6100ae00280210056170c02d807d04b20c8c49b817702d605141918171017219947d4910b064202cc1af8099108e22144358669030e0e3c538829f1be2027c3da83ab075a083c27a40b38166223205cc50d1c16118c52a803c816726a408e8c0881330514191832102d605dc0b88445013219940598957023a193c60d40b382e205dc0b5844501320c4c14f8efd1325027e0bb816b0a5e096c25840998a5e14340658b0d08c6092c246407d800a008402d81450a5e00ac2e1832302e23ea4190816b02ee0c4c49f888b12be26d414f807d1e4e3f3c77e89a680fb3ea44458323127e051429783211dda12d43328153134e395c08e8b6e80b700ac002816b02ee3d44690807d019e016a03ec00502ee34847a8802b0b8605ac0b0899880f7355c1178d5080b709644d6402b800a00840bb86a70a9900160108177178a001404f8031005601ec02d8099004205ac0bb81711332033c7fe84eb017201f2015c09f006200140728099005600840b5817702e201c42a6814f0326) (q (ReplayFast.packedGroup 6 0x70410d83af009a06e446f4081809e06b404f8081009e040612282231679020602781ad013e020411e82230b8632aa040c17312f6013c0d6809f00ea05b40bb823d044617ac2f385ef04fa405c6558265035a013c0e28125125a0474040815113723722006c00d088a187c311812316ee08cc6a881271e8d00a60278101026e048c0818eab03ea013c09b81230c2206fc014412782063aac0c34101824e0404027813702e23cec09141378c22013c2e1412781fe048c02781011e7604da080c15b024e040407f8cb8824f040407f862304550406027812702460404311861f1a92088c79d8d508203013c093822d02463cec08041278c22170a006c00d168a08cc65d400d995a00340a28cba801b049c0ae8c9f001a05346f1823b1ba1003664f85e30dd2003413d918e82bb049c5c78f051761049e0ae8b8f024e2eb40c58ba2824f049c1358f7f0b6639c410341278eee2d9c5618b2b160a3b647a38b3119b22ee417b825712aa049c48a415d839a32ea072c3e101ca0f7a0a6c1ad04ca0a241f080e58ab203920a1c203173607346dc411f835a04c2080c1011aad046e2e18147028638ec0a380ad023e046c5d482391bad050e7bf857b03e9046e0ae82311bda35b40a18d168137006c04d40df8c5e0a6205ec27104a1026e04d81028173046c0f7409b8172096c08280830882094c04d814d0332063c308862d038e02f46548233196d02f606f8b9f16ea2eb45d78b970b8e165405e87550f2605ac2ff8b63049a27520e3c1c704a6053459f8237194d071e129814d047608bc59e418f84a605342e18198817302e40f980c2829b0954138809e828f099412d4137999e32ec1188cac8267027c0fa4131813e024a07ac10101ea186c10e41019a9a08a46a240f59b4a186c6a240cb9d0a15cc081403ba31e03fc01d8182818f384c8bc40a781b206d41058bf317ce07fc5fe401d84ce007204ac20b03f101ee8c590c680930d5c8b7403d9a52020c081401b80f20a74038807904a209c41f08005003601242fb80cb00f606d4318844109f6081401e8131018d01ee04a8079000a006c09b807104a209c41f080cb009217dc07a80a700f618c4220809280f717dc03d8968814f029c75a40f5809217dc002801b026e09bc0808075038e39742ac8e65072e03d2080c07900e2094413883e10196006c02485f7012a024c002807500e211043188123015a02747738ba521fe0d9c4b44095819601242fb8005003604dc038807904a209c41f084eb00ea086c04989c5020202b404e8a9d1dce2e948c090ff15422ad404a90128203001400d8251019613b4056809903c9032e02485f7000a006c09b825100f201d403880cb231e2da434380f784de09c40f540cb80f201c4128827107c2030e12780c2818f031c117814c818f35f41128d808187326c6548223196d0126128827104b6012403c87b100e20f840c7404984a209c403c807107c2024c002801b026e271402680490265006e128801b019603dc12d401b8202006c063807100f2094413883e101b6030c0da814704d2373411a8db684d3062c1188dbe828f37946e1822f1ba5006e12d82510036032c07bc62f1fe1032e128807100f209c41f080750196051a00dc25100e2009408080dd00f201d40a3801b04d101ee07b8259078204640fb807b1ac509a67348269050908161028d9f1b3208c46d44205840a36c41148dca840b088c11e8dbc826307dc1028272804304c4010407780ee008204cc099004106760ce80208097012c0104209841200820a4c149004109a6134802085433d4c01040d181a200820a3c1470041006e00d802083a3074401041d783ae00820c9c1930041053e0a78020853f309401040bf817e008211fc23f00410a761e8802085332ce4010429398660082148cb1700410a3e8858020851b4084010428b94c60082144c9e900410a1e5278020850b3b3401042839f760082140cf55004109f63d0802084f73b8401042778ec60082138c52f004109b62a2802084d7131c010426589aa0082131c6a100410986353802084bf1a94010425b8a9a008212ac5470041094e2878020829b05346bd42519ffa0082127c24f194e089464c424f845e053464b424b82fa00140bd40cb8042032c1258ca7031632aa125c22f046a32e2116c621197108ae640815b18fd063e65e8cc7045e32ba0c3c0210a5e041405481030c2207d40c78441087615642ad81230c12061a113c3b31fd508761148db6841f083c10e8ba7047a2ed210ec255048a3752107cdad172207346d34203846208e45d341fd98e200820fdc3911bfd014628581850de6382402882271465008e14f850b06ca008c15f915c81e318dc08180f1020907ce2d182e68237046c5ba82331a9d07be5b98d55043a046c2f18d5683c71bd420e805883c3463c0dfc031037d076e12c8152838b170449681fc835b133c01041a59dea05e20d1d02b0041055e0188156823f2e746dd811f039a371c0df918e832314a41c28dfb200502be082810302f6133403080ae81e311040784187887e32320b8c171030e37041118dd0830f08f41148db482e336ac6cd82311b45059e0b38c9882d7185c2e382530b2e17fa0b3cb3f045a329a0aacb3b0466325a0a2c2451689050e11588ea826731f463d822f18f103c631a80f103e904c626c8b0b084d) (ReplayFast.packedGroup 6 0x3e005882d04a60a4c45a81dd001606740e88313005e003c673831f137a02dc00a872d1f6e03f401b89b9148500de83380e8802b381470089dd01f9003e129800b033a07441928283009e084c3328d29137a006c0ee825509de13c400780ab171603340a8837b14422402007c04f003600f400780dd00e6005484780af027500be03f800a803b098c14f400b805e0074005861104b600dc03e80df033100de0ee8f5103ba1ddc00e809b00162b0c1f083df1e8e075458e80e6805f00740ee802f041a00dc017c03b003a00bc0db403b803a026c0ee87771e0a15ac5a68f7f0dea04d47c9817e806f0074061402f803a053c12d800b007618bc73b40278136060c018905e803b002c0ee8265005e0034082805b02e609f47ae80271efe120c62a82e3003a086c4954027804e024c132806f001600bc132800d03ba041402d8125006e18bc661403784fa04140b9804d05c60a9470b8f8c805f20b40ee8999004e002c0038265164a05b40178c7918f606a41118e9b18ed00be05f8000804f07742f1805e8017009c029817704fa002c1328037233e0454037802e80a7009c1328037233e0262005c02704ca00dc8cf808100a6009c0bb8265006e03fc016892502da07740428071013a0c34005409d82da05dc0ee87b100e209bc0f6409980a6020601b806b83ba178a01bc037004e017e0ee814d01d900de013826501263dfc01b8ca71956314c065817703fe322a01bc027012607741328037079e06a40008999094a021c0b7816d0102032c8c94027813206dc013802d00be463c04c80c280bf08fc013802d0136096c3d890e5013624943c0826f1229009e04c809b03ba06cc0cc80370af2463c11f899900be01ac49680270e86072a035c0990332096c3d881b3006e463c11f8579016e031c04d820a80bf026c04c81b3088200dc0cc918f047e096c3d880b30146027406c8eb900be28348478f7d00d5027604c81dd0332096c3d880b9013606cc2bc809d018e03ac2d280e681d702640d98f030331039e3c087fe818f3a8c13740b383ba02640cc825b0f6202e4130809b036615e409790c50b82169413a409d8ff203cc075822f164d02660ee809b025e026404d801307c102660ee8f470bc62f4a03ac0cb018d014e0298166801701540054071835a013c12e404d9eba099400681ad0cca054465f402f82e625ec02781ad00ea01c40b6817704ca03e404e8a9d005e3b9c8c080b309e611b4199809901ce076408e81e4805f03e40bb800d04ca06b43328151005e35746c681f7009901be131806f042903c602781ad029a03c2088c04f035a05342f180e0811f0414047809f0221032e0658233039a32aa076c19501c1031e65380ed197102fe5188c1e803b007460b40ad974230b2043cc21184e08c4611404ba22e39ec19180c6803f007c06c80ad0095007e025836901120e4c00f8217220e021c2619120810f085c1c990f9098619ea025c3690096022410b916104860b3c537404b81b235d408280870096070c05f40d584a616a4020405f80be0352040c081023636040e68d82823708e41198d8681f705bc13280fb02da3dfc76a4117828637545da82331b89040607d816d04ca041401b83cf0aba11bc0808103088a01748348f0904da044622080370252046a080c4ad1e72156404740fb960a024a078c5e31f6a083a065cb4304622cf2054c247133902065c08b7f04622e0a03bc5c30125014e0808154801b013c0d68265010202a4006807703c2032c088827d01e205b4343867f000226e407d8d35187a35ec693827f05ee129402940fb8632256c07d8d43094a30da078c04f035a03c403b4111809e170c03bc00d01520994027807700e204447bf8e9b0ab2077c0f24111809e047a03bc04f035a04cc027826501520034081808f0ab22ffc803400d80ee02a413281ad009e0034088808f837e0f3a006c077001a02a40d6804f011e041408181a9026615fc55a8ff90c61023e2ad855900ee0034054804f035a0c3c049857f0c62183c0d4808e80ef02a4006827d010209940d6804f03c2045c0b9816d038a15dc87a857b024e04b403b844f04ba06ea096cbd11a1635fc0fb8d4a824f07241318692822f013c0d680f1819609940f0808102a9003602785c3015200343d7839100860cd408b80f100e205b418341178f5e09940d6804f037e0f3c0d481bb02da2ad4082400d8152099402781171efe06fc3058feb02460414081800d0156027455a812702f246ac3f68ba48247099402781bf1fd6182c7bf81ad02e625ec171821b005225d208bc0a9035a013c088c0f102da045c04940f1835a013c082810303ea1ddc03083e50b5a2ad418640a982ee04140818265009e02b405480f106460c840e081110882463c3c383cf050e00a42ac8bff0246054c0f3412384c204a2078c265009e03c47bf811081e303c40278177020a110404081ad0246032c0aa412382ee013c0d6813281e305dc08280a902ea25ec0818265035a013c088918f001a048c10d812701e218c4131877f0259049e0d681d28247013c0bb8105015209941e78559231e040c18f8bff065504460bb804f010206b404f8154810306b40278223048a027c0408177167902061dd8081089202a404e815f1ece3ac402781ad013e09141118b3d035a05cc0b680f909ee04448c08335067a))) (q (q (ReplayFast.packedGroup 6 0x170c0074001801606b40278f5100ee06b40278f51001a26640bb826501fe3a6c0188f7f010e294400e81a9000100762528c8b03fe32aa004c0030016007400d8079035a002200ec28100aa00940d883330b22001c001800b03ba00d4097801d0432007c13286ab02ae1eb413b401f804a1644001800b003a06840ee8999006a0a0c7a8867d0ad100760058025050201540d885910006001c06b80a3014a17cc355400784b609940ee8999032a007474d81a9000d007612d8195003d00360ee80030016006c03c800982ee170c0918130800f02b400040038006013c13281dd00160074072800702da170c03a400783ba000c132804f003a03940068999000e3a6c0d48008800f07740018265009e001c00e80e5034a01d200ec003009e0774005801d032a000c00fc00b009e01da004c009147500762e180e08023044403a40078006002c02785c300560c84191800d000e077400f8011003a02840718f851fbe091c0da8a66803f0774690401d8006002c02785c300560c8400681dd00220284071806d048e18ca008c003009e002c2e1802b01e2045a006c0070006013c005800d00220c8c190802b0b86040c7f291670f76067a008c0110006003402781dd0016170c080801d1e2619f400080e304b21b4200ec179000e454485187408023001c001804f001605cc0b4810502060a3c04185c313aa401a003c393051a001c00880098016000c02780a90011001e003801d0006013c13281dd01f6007c26d8664803f001c001804f088a0074132800b003e0d9c08487c4803f32e40ed8cbe803b000c00bc04f0016170a003c00304ca001c80a8664800f0774001867d0022405400b8de10142001c6ae40178006099400885f1000e31ea008c003009e09940ee800b001a010c0eb9015012e0224222826d031a004451b80170052089c02385c31ce603d465c40178cca19f407181531bc1004e005801f222e15dc0118660801f3d440db400983ba20d4097801d0fad000e0048003003620b2001c25304aa002c00780db00260da43d78003036a320a009c009000a003c01380130036009406c8bcd005a094c276915f0016036c00b85a1014d005e004800503ba004c00780270036009406c8bcd005a094c276915f0016036c33c801f014d004e00480050036009400780d9179a00b40ee812f016a005c013825309da457c00580db00262f7c0fd8ea9001616940534013801200141db801b004a003c06c8bcd005a077409780b5002e004c013899904be05f4067813b04820f9c38f8290801f002400283b703ba266412f800b072638d41d783370162003c14c8563008e19e40678009000a0edc12f8e35001643e40078299138e13b413b8393075e0cdc2bf879d20523c442758a4b006e05947958039189a04640a9813e8073043c0de400f83ba0e4c0048005075e0cdc05890f9076e0094275801b1332097c097800b011604ac3d48e3b1c7a033c33181651e5624dc0078880806f07741c98009000a0ebc71a90f9004a13b4129801b025e002c01d802d043204ac8af80390b5600dc020403b8726002400283af066e38d487c83b709da097c00582770532292c2bf879d205200de78883c0801300dc01d8009008a1bd4195404583ba00247998198806f0c8c01b403b8012016200fc55d21f500260ee800b009a0144004839106422a0400a8183025e3e042e181fd039e04ea004c04d00a2096c12f81dd073a002c2e1804b00a61c2440b80091bfa07f40d786f5003e07446948fe50626110402280e312022d4c49b875111e200ec068401f9bfa002c2e181af0dea07740e78035004a16fc2b0881704b6097c097801f008e0a6476485990129007e0058069003e0252004c1dd07260eac004818080a7002c02685c30af2109a028c5a103ba002c0d485be809b01ac20a814f04b6168c27482a0808b07a40a989008077235c23b8106806f43e4013c323002a00dc013800b01b60a2c1058bda806f002c0da4023826a0824011402796ca0362011c023026a099410f8037000a009a01bc13504ca060c191802f80160a12011c265026a064c731401d905a125c005801d028e096c1db829f02ee027c2e1808f03e90076005825f133a267c062850b06ca22d400e8937004625548e1804311da2c7c48a4023871e142c514802317aa1f1c0288313032e23b200ec00b133a031445a84971f020c8c87c867d12aa036c0da8673019227b200ac1d10135002602781d1003a0024027828b002a060c085816300c6098414581d101b6082c0da8b2d17e607c45f54009809e053c0e8826100120194017828b02c6042c0c1841701aa09dc15084fb014d00be0e8804f003900260e8804f033205948a88009003b0584323400984c20a2c004401583a2013c02b8bdf002e034c0b2915104c2181c07b8250801f0ad44c98fa30df61f04022400b801e002c0ce896a801f002c00e8015001e066c6758015001e066c44080150076003c017819107060e943968e05154a128c0a081390a56184401b402f807600bc00a800f033618442948385108e2314026850b233640bc1108aef1c361cb4337866d0ada3804338869e809b211c4628ae9112900ee00a8295001d00de4cf8357074a1cbc70486f30e6a06142858e1b1532270c4e884df0ada024405d85c90f221772017c00b009e058200ac1dd1331) (ReplayFast.packedGroup 4 0x13bc8b7807b06a6056442e400980162672003c0010006002c1428001000e006c0cc8059039206240d18a531e660caa003c0010036026c01e8103007e000400d809b007a040c00a8d290006002c003824b001209245d282d100c2109c22090cd05090026000809b1a520044004801b02060034007401180020582007c001000e092c00d809b015e34a4019813b021a45a400a8003020600f40a782a101ba15e4192800b072e205c0904009800209e404d40078002026c13c8001013634a400d810315a204f412d80b7002a0c4c005800700261a3c78c8f1f17ca07246768189063e0a4c12a852100120e148c583a3070a1cb47028e01035603f2004c003001625d44dc81e8800f000400d8103013634a4003800904220036220802080130004001802e800f000400d810300ba005404d803d00060c940a58019037e0082000c017009e00440b68000800b0014001800b000e013c12c85c3168601b440c829718fd001e002818102f6001c16981e2800f02f40028999000e0cac7998cf301de08045978b3d093e2d02003c00b000e168c780814f149a0a82003c00b018100161298001000e003c01a84eb09da002c0018285011a0034002817d02260024033800b003a267445a882d1102264c1ab89d70a12207a00ec00312d5003e00081490016)) (q (ReplayFast.packedGroup 2 0x2440c8839215a001439688e1001a214c3ea815914e61f4a006c007001220640058839000a1cb414b8048800b001c004800b10720e3c29080048013001c1c78521001225ac006800f13ad0036003800912d60a6c1388999215a0e3c097852110ce0034007c72d000b38140d3813d000900360038271025e) (ReplayFast.packedGroup 1 0xc00082508007000c00280251169001600380050016009410581b521d100160038271025e002c4cc84ef071e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25272 : (runProg 6 (evenMask 217) (s25272,get4 s25272 0) p25272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h60 h64 h76 h80 h88 h102 h103 h104 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have u63 := (R (R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124) u127 127)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s25272 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4824,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z1005 20),Z6066,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1830,(R (R Z7188 u16 16) u80 80),Z1830,Z1830⟩,Z2817⟩,⟨⟨(R u1 Z207 1),(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u20 Z1207 20),(R Z6354 u88 88),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2170,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2170,Z2170⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z5524 u39 39) u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1394,(R Z6616 u104 104),Z1394,Z1394⟩,⟨(R u45 Z2330 45),Z7513,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3463⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z5766 u39 39) u103 103),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1555 29),(R Z6831 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2555 113),(R Z7697 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4864,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,Z6144,Z1095,Z1095⟩,⟨Z1860,(R (R Z7298 u16 16) u80 80),Z1860,Z1860⟩,Z2853⟩,⟨⟨(R u102 Z282 102),(R (R Z5255 u60 60) u124 124),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u29 Z1260 29),Z6428,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2199,(R (R Z7450 u16 16) u80 80),Z2199,Z2199⟩,Z3304⟩,⟨⟨(R Z483 u12 12),(R (R Z5581 u60 60) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1445 76),Z6734,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2382,(R Z7575 u88 88),Z2382,Z2382⟩,Z3575⟩,⟨⟨Z722,Z5839,Z722,Z722⟩,⟨(R Z1628 u64 64),(R Z6857 u104 104),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2603 113),(R Z7742 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3830⟩⟩,⟨⟨⟨Z88,Z5063,Z88,Z88⟩,⟨Z1140,Z6258,Z1140,Z1140⟩,⟨(R u102 Z1969 102),Z7364,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u113 Z2933 113)⟩,⟨⟨Z317,(R (R Z5307 u60 60) u124 124),Z317,Z317⟩,⟨Z1327,(R Z6480 u88 88),Z1327,Z1327⟩,⟨Z2253,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2253,Z2253⟩,Z3326⟩,⟨⟨Z525,(R (R Z5650 u60 60) u124 124),Z525,Z525⟩,⟨(R u93 Z1491 93),(R (R Z6786 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7641 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3639⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5968,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R (R Z1735 u33 33) u38 38),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7782,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5124 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1187,(R (R Z6312 u16 16) u80 80),Z1187,Z1187⟩,⟨(R u45 Z2084 45),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2993 u124 124)⟩,⟨⟨Z354,Z5462,Z354,Z354⟩,⟨Z1356,Z6544,Z1356,Z1356⟩,⟨(R u109 Z2313 109),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3412⟩,⟨⟨Z557,(R (R Z5705 u60 60) u124 124),Z557,Z557⟩,⟨(R u29 Z1508 29),(R Z6810 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3725⟩,⟨⟨(R Z988 u81 81),Z6004,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2764,(R Z7815 u104 104),Z2764,Z2764⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4841 u39 39) u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1009 20),Z6106,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1834,(R (R Z7196 u16 16) u80 80),Z1834,Z1834⟩,(R Z2836 u103 103)⟩,⟨⟨Z244,(R (R Z5180 u60 60) u124 124),Z244,Z244⟩,⟨(R u20 Z1212 20),Z6378,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2182,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z2182,Z2182⟩,Z3158⟩,⟨⟨(R u1 Z414 1),Z5538,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,Z6636,Z1408,Z1408⟩,⟨(R u45 Z2336 45),Z7525,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3495⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5780 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6840 u104 104),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2575,(R Z7707 u104 104),Z2575,Z2575⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4877 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1107,Z6162,Z1107,Z1107⟩,⟨(R Z1867 u104 104),(R (R Z7304 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z2866 u64 64)⟩,⟨⟨(R u102 Z286 102),Z5266,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1286 93),Z6440,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2219,(R (R Z7454 u16 16) u80 80),Z2219,Z2219⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z495,(R (R Z5600 u39 39) u103 103),Z495,Z495⟩,⟨(R u29 Z1469 29),Z6741,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7582,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3596⟩,⟨⟨(R Z748 u16 16),(R (R Z5850 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z6862 u64 64) u104 104),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2613 113),Z7748,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5071,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1145 u88 88),Z6278,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u102 Z1973 102) u104 104),Z7386,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,Z2946⟩,⟨⟨Z331,Z5427,Z331,Z331⟩,⟨Z1333,(R (R Z6492 u64 64) u88 88),Z1333,Z1333⟩,⟨Z2270,(R (R Z7471 u16 16) u80 80),Z2270,Z2270⟩,Z3339⟩,⟨⟨(R u76 Z539 76),Z5661,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1495 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2484 u80 80),(R Z7646 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3647⟩,⟨⟨(R Z934 u81 81),Z5978,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u102 Z1751 102),(R (R Z6944 u16 16) u80 80),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2687 49),Z7794,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3883⟩⟩,⟨⟨⟨Z139,Z5131,Z139,Z139⟩,⟨Z1194,(R (R (R Z6320 u16 16) u80 80) u104 104),Z1194,Z1194⟩,⟨(R u109 Z2121 109),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2998 u124 124)⟩,⟨⟨Z360,(R (R Z5482 u39 39) u103 103),Z360,Z360⟩,⟨Z1360,Z6574,Z1360,Z1360⟩,⟨(R u109 Z2317 109),Z7494,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3420⟩,⟨⟨(R u76 Z595 76),(R (R Z5728 u39 39) u103 103),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1528 93),Z6815,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2524 49),(R Z7674 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3735⟩,⟨⟨(R u20 Z993 20),Z6014,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1818,(R Z7095 u88 88),Z1818,Z1818⟩,⟨Z2773,(R Z7831 u64 64),Z2773,Z2773⟩,Z4799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4849,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),Z6118,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1838,(R Z7203 u88 88),Z1838,Z1838⟩,Z2840⟩,⟨⟨Z258,Z5211,Z258,Z258⟩,⟨Z1216,(R Z6404 u88 88),Z1216,Z1216⟩,⟨Z2186,(R (R Z7441 u16 16) u80 80),Z2186,Z2186⟩,Z3202⟩,⟨⟨Z455,(R (R Z5560 u39 39) u103 103),Z455,Z455⟩,⟨Z1412,Z6660,Z1412,Z1412⟩,⟨(R u109 Z2358 109),Z7552,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3512⟩,⟨⟨Z671,(R (R Z5819 u39 39) u103 103),Z671,Z671⟩,⟨(R u93 Z1580 93),Z6846,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2579 49),Z7718,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4886 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1116,Z6212,Z1116,Z1116⟩,⟨(R (R (R Z1894 u33 33) u38 38) u39 39),Z7317,(R (R (R Z1894 u33 33) u38 38) u39 39),(R (R (R Z1894 u33 33) u38 38) u39 39)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u102 Z292 102),Z5275,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1299 93),(R Z6458 u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2237,(R (R Z7458 u16 16) u80 80),Z2237,Z2237⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u76 Z499 76),(R (R Z5614 u60 60) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6774,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2412 109),Z7620,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3617⟩,⟨⟨(R Z773 u80 80),(R (R Z5863 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1654 u88 88),Z6869,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2617 113),(R Z7769 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5095,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1154,(R (R Z6296 u16 16) u80 80),Z1154,Z1154⟩,⟨Z2047,(R (R Z7401 u16 16) u80 80),Z2047,Z2047⟩,(R Z2969 u60 60)⟩,⟨⟨Z343,Z5441,Z343,Z343⟩,⟨Z1345,Z6508,Z1345,Z1345⟩,⟨(R u76 Z2277 76),(R (R Z7475 u16 16) u80 80),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3372⟩,⟨⟨(R u76 Z544 76),(R (R Z5681 u39 39) u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1499 93),Z6795,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),(R Z7654 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3665⟩,⟨⟨Z979,Z5986,Z979,Z979⟩,⟨Z1765,(R (R Z7015 u64 64) u104 104),Z1765,Z1765⟩,⟨Z2731,(R Z7803 u104 104),Z2731,Z2731⟩,Z4753⟩⟩,⟨⟨⟨(R u76 Z172 76),Z5141,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1198 u88 88),(R (R Z6334 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2136,(R (R Z7421 u16 16) u80 80),Z2136,Z2136⟩,(R u63 Z3017 63)⟩,⟨⟨Z369,(R (R Z5491 u60 60) u124 124),Z369,Z369⟩,⟨Z1369,Z6584,Z1369,Z1369⟩,⟨(R u109 Z2321 109),(R Z7500 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3451⟩,⟨⟨(R u76 Z605 76),Z5736,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1532 93),(R Z6820 u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2530 49),(R Z7679 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3758⟩,⟨⟨(R u20 Z997 20),Z6024,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1822,(R (R Z7117 u64 64) u88 88),Z1822,Z1822⟩,⟨(R u102 Z2779 102),(R Z7841 u64 64),(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z4806⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4856 u60 60) u124 124),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 Z1076 93),Z6134,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1853,(R Z7269 u104 104),Z1853,Z1853⟩,Z2846⟩,⟨⟨Z275,(R (R Z5227 u39 39) u103 103),Z275,Z275⟩,⟨(R u20 Z1220 20),(R Z6418 u104 104),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2192,(R (R (R Z7445 u16 16) u80 80) u104 104),Z2192,Z2192⟩,Z3208⟩,⟨⟨Z476,(R (R Z5569 u60 60) u124 124),Z476,Z476⟩,⟨(R u20 Z1418 20),Z6680,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2362 109),Z7564,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3540⟩,⟨⟨(R Z718 u80 80),(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1591 93),Z6850,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2589 49),Z7734,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4898 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,Z6242,Z1127,Z1127⟩,⟨(R u102 Z1956 102),(R Z7336 u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u49 Z2895 49)⟩,⟨⟨Z302,(R (R Z5295 u60 60) u124 124),Z302,Z302⟩,⟨Z1310,(R Z6470 u88 88),Z1310,Z1310⟩,⟨Z2241,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2241,Z2241⟩,Z3320⟩,⟨⟨Z505,(R (R Z5635 u60 60) u124 124),Z505,Z505⟩,⟨(R u93 Z1487 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2456 u64 64),(R (R Z7635 u88 88) u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3632⟩,⟨⟨(R u20 Z894 20),Z5956,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6874,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2660,(R Z7774 u104 104),Z2660,Z2660⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5112 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1169,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1169,Z1169⟩,⟨(R (R Z2052 u38 38) u39 39),(R (R Z7405 u16 16) u80 80),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,Z2979⟩,⟨⟨(R Z350 u103 103),Z5452,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1351,Z6534,Z1351,Z1351⟩,⟨(R u76 Z2286 76),(R (R Z7481 u16 16) u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3384⟩,⟨⟨(R u76 Z548 76),Z5691,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1504 29),Z6803,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),(R (R Z7662 u88 88) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3691⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z5994,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R (R Z7074 u16 16) u80 80) u104 104),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2749,(R Z7808 u104 104),Z2749,Z2749⟩,Z4761⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5154 u60 60) u124 124),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1203,(R (R Z6344 u16 16) u80 80),Z1203,Z1203⟩,⟨Z2156,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2156,Z2156⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z380,(R (R Z5503 u60 60) u124 124),Z380,Z380⟩,⟨Z1382,Z6596,Z1382,Z1382⟩,⟨(R u109 Z2325 109),(R Z7506 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3456⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z5750 u60 60) u124 124),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1536 93),(R Z6826 u88 88),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2551 113),(R (R Z7687 u64 64) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3764⟩,⟨⟨(R u20 Z1001 20),Z6050,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1826,(R Z7150 u104 104),Z1826,Z1826⟩,(R u63 Z2796 63),Z4815⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4830 u39 39) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1006 20),(R Z6070 u104 104),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1831,(R (R (R Z7190 u16 16) u80 80) u88 88),Z1831,Z1831⟩,Z2820⟩,⟨⟨(R u65 Z221 65),(R (R Z5170 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1209,Z6358,Z1209,Z1209⟩,⟨Z2176,(R (R (R Z7430 u16 16) u80 80) u88 88),Z2176,Z2176⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5526,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1395,(R Z6622 u104 104),Z1395,Z1395⟩,⟨(R u45 Z2332 45),Z7516,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3464⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5768,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1556 29),Z6833,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2556 113),Z7699,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4865 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1098,Z6146,Z1098,Z1098⟩,⟨Z1864,(R (R (R Z7299 u16 16) u80 80) u104 104),Z1864,Z1864⟩,Z2856⟩,⟨⟨(R u102 Z283 102),Z5256,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u29 Z1261 29),Z6432,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2205,(R (R Z7451 u16 16) u80 80),Z2205,Z2205⟩,Z3305⟩,⟨⟨(R u76 Z486 76),(R (R Z5584 u60 60) u124 124),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1451 76),Z6735,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2383 45),(R Z7576 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3589⟩,⟨⟨Z724,(R (R Z5840 u60 60) u124 124),Z724,Z724⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6858 u104 104),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),(R Z7743 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5066,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1142 u88 88),(R Z6262 u104 104),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u102 Z1970 102),(R Z7370 u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z323 u39 39),Z5308,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1328,(R Z6484 u88 88),Z1328,Z1328⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3328⟩,⟨⟨Z530,(R (R Z5655 u39 39) u103 103),Z530,Z530⟩,⟨(R u93 Z1492 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7643 u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3642⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5970 u16 16) u80 80),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1736 u33 33),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7783,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5125,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1191,(R (R Z6314 u16 16) u80 80),Z1191,Z1191⟩,⟨(R u109 Z2110 109),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2994 u124 124)⟩,⟨⟨Z356,(R (R Z5465 u39 39) u103 103),Z356,Z356⟩,⟨Z1357,Z6548,Z1357,Z1357⟩,⟨(R u109 Z2314 109),(R Z7489 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3413⟩,⟨⟨Z564,(R (R Z5714 u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1509 29),Z6811,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2515 113),(R Z7667 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3726⟩,⟨⟨(R u20 Z990 20),Z6006,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7082,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u102 Z2768 102),Z7818,(R u102 Z2768 102),(R u102 Z2768 102)⟩,(R (R Z4776 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4842,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z1010 20),Z6108,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1835,(R (R Z7199 u16 16) u80 80),Z1835,Z1835⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨Z247,(R (R Z5187 u60 60) u124 124),Z247,Z247⟩,⟨(R u20 Z1213 20),Z6394,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2183,(R (R Z7435 u16 16) u80 80),Z2183,Z2183⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z5539 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,Z6640,Z1409,Z1409⟩,⟨(R u45 Z2339 45),Z7528,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3505⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5783 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),Z6841,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),(R Z7708 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4879 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,Z6164,Z1108,Z1108⟩,⟨(R Z1869 u104 104),(R (R Z7305 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2867⟩,⟨⟨(R u102 Z288 102),(R (R Z5269 u39 39) u103 103),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1287 93),Z6444,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2223,(R (R Z7455 u16 16) u80 80),Z2223,Z2223⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R u76 Z496 76),(R (R Z5605 u60 60) u124 124),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1470 29),Z6743,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2395 45),(R Z7587 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3613⟩,⟨⟨Z750,(R (R Z5854 u60 60) u124 124),Z750,Z750⟩,⟨Z1639,Z6863,Z1639,Z1639⟩,⟨(R u113 Z2614 113),Z7754,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5089,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1147 u88 88),Z6286,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z7398 u16 16) u80 80),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,Z2953⟩,⟨⟨Z332,(R (R Z5428 u60 60) u124 124),Z332,Z332⟩,⟨Z1335,Z6500,Z1335,Z1335⟩,⟨(R u76 Z2272 76),(R (R Z7472 u16 16) u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3351⟩,⟨⟨(R u76 Z541 76),(R (R Z5664 u39 39) u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1496 93),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7649 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3649⟩,⟨⟨Z936,Z5980,Z936,Z936⟩,⟨(R u102 Z1755 102),Z6948,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2693 49),(R Z7797 u104 104),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3884⟩⟩,⟨⟨⟨Z141,(R (R Z5135 u60 60) u124 124),Z141,Z141⟩,⟨(R Z1195 u88 88),(R (R Z6326 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2999⟩,⟨⟨Z363,(R (R Z5484 u39 39) u103 103),Z363,Z363⟩,⟨Z1362,Z6576,Z1362,Z1362⟩,⟨(R u109 Z2318 109),Z7495,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3422⟩,⟨⟨(R u76 Z599 76),(R (R (R (R Z5729 u39 39) u60 60) u103 103) u124 124),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1529 93),(R Z6817 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2525 49),(R Z7675 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3739⟩,⟨⟨(R u20 Z994 20),Z6016,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1819,Z7103,Z1819,Z1819⟩,⟨(R u102 Z2774 102),Z7833,(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z4801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4851 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1050 29),Z6120,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1846,Z7224,Z1846,Z1846⟩,Z2841⟩,⟨⟨Z261,(R (R Z5214 u39 39) u103 103),Z261,Z261⟩,⟨Z1217,Z6408,Z1217,Z1217⟩,⟨Z2187,(R (R Z7442 u16 16) u80 80),Z2187,Z2187⟩,Z3205⟩,⟨⟨Z459,(R (R Z5562 u39 39) u103 103),Z459,Z459⟩,⟨Z1413,Z6664,Z1413,Z1413⟩,⟨(R u109 Z2359 109),Z7553,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3528⟩,⟨⟨(R Z694 u16 16),(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1581 93),(R Z6847 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2586 49),Z7719,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4887,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1117,Z6216,Z1117,Z1117⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z7320 u88 88),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨(R u102 Z293 102),(R (R Z5288 u39 39) u103 103),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1304 u81 81),(R Z6460 u88 88),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2238,(R (R Z7459 u16 16) u80 80),Z2238,Z2238⟩,(R Z3316 u124 124)⟩,⟨⟨(R u76 Z500 76),Z5615,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1484 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),(R Z7622 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3618⟩,⟨⟨(R Z774 u80 80),(R (R Z5866 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1655 u80 80),Z6871,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2628,(R Z7770 u104 104),Z2628,Z2628⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5099 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1155,(R (R Z6298 u16 16) u80 80),Z1155,Z1155⟩,⟨Z2048,(R (R Z7402 u16 16) u80 80),Z2048,Z2048⟩,(R Z2970 u60 60)⟩,⟨⟨Z347,Z5443,Z347,Z347⟩,⟨Z1347,Z6510,Z1347,Z1347⟩,⟨Z2279,(R (R Z7476 u16 16) u80 80),Z2279,Z2279⟩,Z3373⟩,⟨⟨(R u76 Z545 76),(R (R Z5683 u39 39) u103 103),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1501 29),Z6799,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2491 49),(R Z7658 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3668⟩,⟨⟨Z980,Z5988,Z980,Z980⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z7068 u16 16) u80 80),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2734,(R Z7804 u104 104),Z2734,Z2734⟩,Z4755⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5145 u60 60) u124 124),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1199 u88 88),(R (R Z6336 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2150,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2150,Z2150⟩,(R u63 Z3018 63)⟩,⟨⟨Z372,Z5492,Z372,Z372⟩,⟨Z1370,Z6586,Z1370,Z1370⟩,⟨(R u109 Z2322 109),(R Z7501 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3452⟩,⟨⟨(R u76 Z606 76),(R (R Z5740 u60 60) u124 124),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1533 93),(R (R Z6821 u88 88) u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2532 49),(R Z7683 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3759⟩,⟨⟨(R u20 Z998 20),(R Z6026 u64 64),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1823,Z7124,Z1823,Z1823⟩,⟨(R u102 Z2780 102),(R Z7845 u64 64),(R u102 Z2780 102),(R u102 Z2780 102)⟩,Z4809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4857,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),Z6136,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,Z7280,Z1854,Z1854⟩,Z2847⟩,⟨⟨Z276,(R (R Z5232 u60 60) u124 124),Z276,Z276⟩,⟨Z1221,(R Z6420 u104 104),Z1221,Z1221⟩,⟨Z2193,(R (R Z7446 u16 16) u80 80),Z2193,Z2193⟩,Z3209⟩,⟨⟨Z477,Z5573,Z477,Z477⟩,⟨(R u20 Z1424 20),Z6696,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z7567 u88 88),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3559⟩,⟨⟨(R Z719 u80 80),(R (R (R (R Z5829 u39 39) u60 60) u103 103) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1593 93),Z6854,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2591 49),Z7736,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4901 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,Z6244,Z1128,Z1128⟩,⟨(R u102 Z1957 102),(R Z7341 u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u49 Z2908 49)⟩,⟨⟨Z305,Z5296,Z305,Z305⟩,⟨Z1321,(R Z6472 u88 88),Z1321,Z1321⟩,⟨Z2242,(R (R (R Z7463 u16 16) u80 80) u104 104),Z2242,Z2242⟩,Z3321⟩,⟨⟨Z510,(R (R Z5640 u60 60) u124 124),Z510,Z510⟩,⟨(R u93 Z1488 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2457 u16 16),(R Z7637 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3633⟩,⟨⟨(R Z908 u17 17),Z5958,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1712,(R (R Z6886 u16 16) u80 80),Z1712,Z1712⟩,⟨Z2666,(R (R Z7775 u64 64) u104 104),Z2666,Z2666⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5117,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1170,(R (R Z6306 u16 16) u80 80),Z1170,Z1170⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z7406 u16 16) u80 80),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,Z2989⟩,⟨⟨(R Z351 u103 103),(R (R Z5456 u39 39) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1353,Z6536,Z1353,Z1353⟩,⟨(R Z2289 u124 124),(R (R Z7484 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3385⟩,⟨⟨Z551,(R (R Z5695 u60 60) u124 124),Z551,Z551⟩,⟨(R u29 Z1505 29),(R Z6805 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),(R (R Z7663 u88 88) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3708⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z5996,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1799,(R (R Z7078 u16 16) u80 80),Z1799,Z1799⟩,⟨Z2752,(R (R Z7811 u64 64) u104 104),Z2752,Z2752⟩,(R (R Z4765 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5155,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1204,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1204,Z1204⟩,⟨Z2158,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z2158,Z2158⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5504,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1383,(R Z6604 u104 104),Z1383,Z1383⟩,⟨(R u109 Z2326 109),(R Z7508 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3458⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (R Z5762 u39 39) u103 103),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1552,(R (R Z6828 u64 64) u88 88),Z1552,Z1552⟩,⟨(R u113 Z2552 113),Z7688,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3767⟩,⟨⟨(R u20 Z1002 20),(R Z6054 u88 88),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1827,(R (R Z7151 u64 64) u104 104),Z1827,Z1827⟩,(R u63 Z2802 63),(R (R Z4818 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4835 u60 60) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z1007 20),Z6078,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1832,(R (R Z7192 u16 16) u80 80),Z1832,Z1832⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨(R u65 Z232 65),(R (R Z5175 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1210,Z6366,Z1210,Z1210⟩,⟨Z2177,(R (R (R Z7431 u16 16) u80 80) u88 88),Z2177,Z2177⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z5529 u60 60) u124 124),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1406,(R Z6624 u104 104),Z1406,Z1406⟩,⟨(R u45 Z2333 45),Z7517,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3465⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5771 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6837,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2557 113),Z7703,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1099,Z6154,Z1099,Z1099⟩,⟨(R Z1865 u104 104),(R (R Z7300 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2859⟩,⟨⟨Z284,(R (R Z5260 u39 39) u103 103),Z284,Z284⟩,⟨(R Z1278 u17 17),Z6434,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2209,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2209,Z2209⟩,Z3306⟩,⟨⟨(R u76 Z488 76),(R (R Z5590 u39 39) u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6736 u88 88),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7577 u64 64) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3591⟩,⟨⟨(R Z745 u16 16),(R (R Z5844 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6859 u104 104),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),(R Z7744 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5067,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1143 u88 88),Z6266,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z7375 u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R u113 Z2939 113)⟩,⟨⟨Z328,(R (R Z5310 u60 60) u124 124),Z328,Z328⟩,⟨Z1329,(R Z6488 u88 88),Z1329,Z1329⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z7468 u16 16) u80 80),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3331⟩,⟨⟨Z531,Z5656,Z531,Z531⟩,⟨(R u93 Z1493 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2467,(R (R Z7644 u88 88) u104 104),Z2467,Z2467⟩,Z3644⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5972 u16 16) u80 80),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R (R Z1737 u33 33) u38 38),(R (R Z6941 u16 16) u80 80),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7785,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5127,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1192,(R (R Z6316 u16 16) u80 80),Z1192,Z1192⟩,⟨(R u109 Z2115 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2995 u124 124)⟩,⟨⟨Z357,(R (R Z5470 u60 60) u124 124),Z357,Z357⟩,⟨Z1358,(R Z6570 u104 104),Z1358,Z1358⟩,⟨(R u109 Z2315 109),Z7490,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3417⟩,⟨⟨(R u76 Z593 76),(R (R Z5725 u39 39) u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1510 29),Z6812,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7671 u88 88),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3729⟩,⟨⟨(R u20 Z991 20),Z6008,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1815 u97 97),(R Z7083 u88 88),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u102 Z2770 102),Z7819,(R u102 Z2770 102),(R u102 Z2770 102)⟩,(R (R Z4781 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4846 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1013 20),(R (R Z6110 u16 16) u80 80),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1836,(R (R Z7200 u16 16) u80 80),Z1836,Z1836⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨Z249,(R (R Z5190 u60 60) u124 124),Z249,Z249⟩,⟨(R u20 Z1214 20),(R Z6398 u64 64),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2184,(R (R (R Z7436 u16 16) u80 80) u104 104),Z2184,Z2184⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z5543 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,Z6656,Z1410,Z1410⟩,⟨(R u109 Z2356 109),Z7533,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3506⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5786 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6842,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2577 49),(R Z7709 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4880 u39 39) u60 60) u103 103) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1111,Z6184,Z1111,Z1111⟩,⟨(R Z1870 u104 104),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2871⟩,⟨⟨(R u102 Z289 102),Z5270,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1292 93),(R Z6450 u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2224,(R (R Z7456 u16 16) u80 80),Z2224,Z2224⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u76 Z497 76),(R (R Z5609 u39 39) u103 103),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1474 29),Z6744,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7606 u104 104),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3614⟩,⟨⟨(R Z771 u80 80),(R (R Z5857 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1645,Z6864,Z1645,Z1645⟩,⟨(R u113 Z2615 113),Z7757,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5090,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,(R (R Z6293 u16 16) u80 80),Z1148,Z1148⟩,⟨(R u102 Z1975 102),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2964⟩,⟨⟨Z334,(R (R Z5435 u39 39) u103 103),Z334,Z334⟩,⟨Z1341,(R Z6502 u104 104),Z1341,Z1341⟩,⟨Z2273,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2273,Z2273⟩,Z3352⟩,⟨⟨(R u76 Z542 76),Z5668,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1497 93),Z6793,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7652 u88 88) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3651⟩,⟨⟨(R u20 Z943 20),(R Z5982 u88 88),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u102 Z1756 102),(R (R Z6981 u64 64) u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2708 113),(R Z7799 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5136,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1196 u88 88),(R (R Z6328 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u63 Z3011 63)⟩,⟨⟨Z365,(R (R (R (R Z5485 u39 39) u60 60) u103 103) u124 124),Z365,Z365⟩,⟨Z1364,Z6578,Z1364,Z1364⟩,⟨(R u109 Z2319 109),Z7496,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3427⟩,⟨⟨(R u76 Z600 76),(R (R Z5730 u39 39) u103 103),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1530 93),(R Z6818 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2527 49),(R (R Z7677 u64 64) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3741⟩,⟨⟨(R u20 Z995 20),Z6020,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1820,(R Z7114 u88 88),Z1820,Z1820⟩,⟨Z2775,(R Z7836 u64 64),Z2775,Z2775⟩,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4852,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1051 29),(R Z6122 u88 88),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1847,(R Z7235 u88 88),Z1847,Z1847⟩,Z2843⟩,⟨⟨Z264,(R (R Z5219 u60 60) u124 124),Z264,Z264⟩,⟨(R u20 Z1218 20),Z6412,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2188,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2188,Z2188⟩,Z3206⟩,⟨⟨Z465,(R (R (R (R Z5563 u39 39) u60 60) u103 103) u124 124),Z465,Z465⟩,⟨Z1414,Z6666,Z1414,Z1414⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7554,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3530⟩,⟨⟨(R Z695 u16 16),(R (R Z5821 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1582 93),(R Z6848 u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2587 49),(R Z7722 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4891 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1118,(R (R Z6236 u16 16) u80 80),Z1118,Z1118⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z7332 u88 88),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨Z294,(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124),Z294,Z294⟩,⟨Z1307,(R (R Z6464 u88 88) u104 104),Z1307,Z1307⟩,⟨Z2239,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2239,Z2239⟩,Z3317⟩,⟨⟨(R u76 Z501 76),(R (R Z5626 u39 39) u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1485 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,(R Z7633 u88 88),Z2435,Z2435⟩,Z3619⟩,⟨⟨Z776,(R (R Z5869 u60 60) u124 124),Z776,Z776⟩,⟨(R (R Z1656 u80 80) u88 88),Z6872,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u20 Z2647 20),(R Z7771 u104 104),(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5100,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1158,(R (R Z6300 u16 16) u80 80),Z1158,Z1158⟩,⟨Z2049,(R (R (R Z7403 u16 16) u80 80) u104 104),Z2049,Z2049⟩,(R Z2972 u60 60)⟩,⟨⟨(R Z348 u103 103),(R (R Z5446 u39 39) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1348,Z6512,Z1348,Z1348⟩,⟨(R u76 Z2281 76),(R (R Z7477 u16 16) u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3375⟩,⟨⟨(R u76 Z546 76),(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1502 29),Z6800,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2492 49),(R (R Z7660 u88 88) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3689⟩,⟨⟨Z981,Z5990,Z981,Z981⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7069 u16 16) u80 80),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2736,(R Z7806 u104 104),Z2736,Z2736⟩,Z4756⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5146,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1200,(R (R Z6338 u16 16) u80 80),Z1200,Z1200⟩,⟨Z2151,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2151,Z2151⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z374 u16 16),(R (R Z5496 u60 60) u124 124),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1376,Z6588,Z1376,Z1376⟩,⟨(R u109 Z2323 109),(R Z7503 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3454⟩,⟨⟨(R u76 Z607 76),(R (R Z5747 u60 60) u124 124),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1534 93),(R Z6822 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2549 113),(R (R Z7684 u64 64) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3762⟩,⟨⟨(R u20 Z999 20),(R (R Z6042 u16 16) u80 80),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1824,(R Z7137 u104 104),Z1824,Z1824⟩,Z2782,(R (R Z4810 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4860 u39 39) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),(R Z6140 u104 104),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1858,(R (R Z7293 u16 16) u80 80),Z1858,Z1858⟩,Z2850⟩,⟨⟨(R u102 Z277 102),(R (R Z5239 u39 39) u103 103),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1254,Z6424,Z1254,Z1254⟩,⟨Z2197,(R (R Z7447 u16 16) u80 80),Z2197,Z2197⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z478,(R (R Z5574 u60 60) u124 124),Z478,Z478⟩,⟨Z1440,(R (R Z6716 u16 16) u80 80),Z1440,Z1440⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z7571 u88 88),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3563⟩,⟨⟨(R Z720 u80 80),(R (R (R (R Z5832 u39 39) u60 60) u103 103) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1606,(R Z6855 u64 64),Z1606,Z1606⟩,⟨Z2600,(R Z7740 u64 64),Z2600,Z2600⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5061,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,(R Z6246 u88 88),Z1138,Z1138⟩,⟨(R u102 Z1967 102),Z7343,(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u113 Z2921 113)⟩,⟨⟨Z308,(R (R Z5300 u60 60) u124 124),Z308,Z308⟩,⟨Z1322,(R Z6476 u88 88),Z1322,Z1322⟩,⟨Z2243,(R (R (R Z7464 u16 16) u80 80) u104 104),Z2243,Z2243⟩,Z3323⟩,⟨⟨Z512,(R (R Z5644 u60 60) u124 124),Z512,Z512⟩,⟨(R u93 Z1489 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7638 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3635⟩,⟨⟨Z926,Z5960,Z926,Z926⟩,⟨(R (R Z1733 u33 33) u38 38),(R Z6900 u64 64),(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨(R Z2675 u124 124),Z7776,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5119 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1172,(R (R Z6308 u16 16) u80 80),Z1172,Z1172⟩,⟨(R (R Z2054 u38 38) u39 39),(R (R Z7408 u16 16) u80 80),(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,Z2990⟩,⟨⟨(R Z352 u103 103),Z5460,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1354,(R Z6538 u104 104),Z1354,Z1354⟩,⟨(R u45 Z2297 45),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3390⟩,⟨⟨Z555,(R (R Z5699 u60 60) u124 124),Z555,Z555⟩,⟨(R u29 Z1506 29),(R Z6806 u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2508 113),(R (R Z7664 u88 88) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3710⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R Z5998 u104 104),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1800,(R (R Z7079 u16 16) u80 80),Z1800,Z1800⟩,⟨(R Z2757 u38 38),(R Z7813 u104 104),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z4769⟩⟩,⟨⟨⟨Z194,(R (R Z5165 u39 39) u103 103),Z194,Z194⟩,⟨Z1205,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1205,Z1205⟩,⟨Z2159,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2159,Z2159⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5506 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1388,(R Z6608 u104 104),Z1388,Z1388⟩,⟨(R u109 Z2328 109),(R Z7509 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3460⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z5764 u39 39) u103 103),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1553,Z6829,Z1553,Z1553⟩,⟨(R u113 Z2553 113),(R Z7689 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3769⟩,⟨⟨(R u20 Z1003 20),(R Z6056 u88 88),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1828,Z7159,Z1828,Z1828⟩,(R u63 Z2805 63),Z4822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4838,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z1008 20),Z6096,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1833,(R (R Z7195 u16 16) u80 80),Z1833,Z1833⟩,(R Z2835 u127 127)⟩,⟨⟨(R u65 Z233 65),Z5176,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1211,Z6368,Z1211,Z1211⟩,⟨Z2179,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2179,Z2179⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u1 Z408 1),(R (R Z5534 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,Z6632,Z1407,Z1407⟩,⟨(R u45 Z2335 45),(R Z7521 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3467⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5776 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1565 29),(R Z6838 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2558 113),(R Z7706 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4876 u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,Z6156,Z1105,Z1105⟩,⟨(R Z1866 u104 104),(R (R Z7301 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R Z2864 u64 64)⟩,⟨⟨Z285,(R (R Z5265 u60 60) u124 124),Z285,Z285⟩,⟨(R u93 Z1281 93),Z6436,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2212,(R (R (R Z7453 u16 16) u80 80) u104 104),Z2212,Z2212⟩,Z3310⟩,⟨⟨(R u76 Z489 76),(R (R Z5595 u60 60) u124 124),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1468 29),Z6739,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2386 45),Z7578,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3595⟩,⟨⟨(R Z747 u16 16),(R (R Z5847 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6861 u104 104),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),(R Z7746 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5070 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1144 u88 88),Z6270,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u102 Z1972 102) u104 104),Z7377,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,Z2942⟩,⟨⟨Z329,Z5420,Z329,Z329⟩,⟨Z1330,(R (R Z6490 u64 64) u88 88),Z1330,Z1330⟩,⟨Z2269,(R (R Z7470 u16 16) u80 80),Z2269,Z2269⟩,Z3337⟩,⟨⟨(R Z536 u12 12),(R (R Z5660 u60 60) u124 124),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1494 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7645 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3645⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5974,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u102 Z1749 102),(R (R Z6943 u16 16) u80 80),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2682 49),(R Z7786 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5130 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1193,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1193,Z1193⟩,⟨(R u109 Z2116 109),(R (R Z7413 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2996 u124 124)⟩,⟨⟨Z359,(R (R Z5481 u39 39) u103 103),Z359,Z359⟩,⟨Z1359,(R Z6572 u104 104),Z1359,Z1359⟩,⟨(R u109 Z2316 109),Z7492,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3418⟩,⟨⟨(R u76 Z594 76),(R (R Z5727 u39 39) u103 103),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1527 93),Z6813,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2523 49),(R Z7673 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3733⟩,⟨⟨(R u20 Z992 20),Z6012,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7091,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u102 Z2772 102),Z7821,(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4847,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,(R (R Z6112 u16 16) u80 80),Z1042,Z1042⟩,⟨Z1837,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1837,Z1837⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z255,Z5208,Z255,Z255⟩,⟨Z1215,(R Z6402 u88 88),Z1215,Z1215⟩,⟨Z2185,(R (R Z7438 u16 16) u80 80),Z2185,Z2185⟩,Z3195⟩,⟨⟨(R u65 Z447 65),(R (R Z5559 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,Z6658,Z1411,Z1411⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7546,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3509⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5817 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6843,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2578 49),(R Z7710 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4881 u39 39) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,(R Z6188 u88 88),Z1114,Z1114⟩,⟨Z1871,Z7309,Z1871,Z1871⟩,Z2877⟩,⟨⟨(R u102 Z291 102),(R (R Z5274 u60 60) u124 124),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1293 93),(R Z6452 u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2236,(R (R Z7457 u16 16) u80 80),Z2236,Z2236⟩,(R Z3314 u127 127)⟩,⟨⟨(R u76 Z498 76),Z5613,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1477 29),(R (R Z6764 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),Z7618,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3615⟩,⟨⟨(R Z772 u80 80),(R (R Z5860 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6865,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),(R Z7758 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5094 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1149,(R (R Z6294 u16 16) u80 80),Z1149,Z1149⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z7400 u16 16) u80 80),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,Z2965⟩,⟨⟨Z340,(R (R Z5440 u60 60) u124 124),Z340,Z340⟩,⟨Z1344,(R Z6504 u104 104),Z1344,Z1344⟩,⟨(R u76 Z2275 76),(R (R Z7474 u16 16) u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3359⟩,⟨⟨(R u76 Z543 76),(R (R Z5669 u60 60) u124 124),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1498 93),(R Z6794 u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7653 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3663⟩,⟨⟨(R Z962 u17 17),(R Z5984 u88 88),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1762 u97 97),Z6987,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2713 113),(R Z7801 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3886⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5140 u39 39) u103 103),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1197 u88 88),(R (R Z6330 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2133 u97 97),(R (R Z7419 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u63 Z3016 63)⟩,⟨⟨Z366,(R (R Z5486 u39 39) u103 103),Z366,Z366⟩,⟨Z1368,Z6580,Z1368,Z1368⟩,⟨(R u109 Z2320 109),Z7498,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3430⟩,⟨⟨(R u76 Z601 76),(R (R Z5735 u60 60) u124 124),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1531 93),(R Z6819 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),(R Z7678 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3756⟩,⟨⟨(R u20 Z996 20),Z6022,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1821,(R Z7115 u88 88),Z1821,Z1821⟩,⟨(R u102 Z2776 102),(R Z7839 u64 64),(R u102 Z2776 102),(R u102 Z2776 102)⟩,(R (R Z4805 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4855,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),Z6128,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,(R Z7240 u104 104),Z1848,Z1848⟩,Z2844⟩,⟨⟨(R Z270 u38 38),Z5224,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u20 Z1219 20),Z6416,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2189,(R (R Z7444 u16 16) u80 80),Z2189,Z2189⟩,Z3207⟩,⟨⟨Z466,(R (R Z5564 u39 39) u103 103),Z466,Z466⟩,⟨(R u20 Z1415 20),Z6668,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2361 109),(R Z7556 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3531⟩,⟨⟨Z696,(R (R Z5824 u39 39) u103 103),Z696,Z696⟩,⟨(R u93 Z1590 93),Z6849,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2588 49),Z7723,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4895 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1121,Z6238,Z1121,Z1121⟩,⟨(R u109 Z1917 109),(R Z7333 u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z300,(R (R Z5290 u39 39) u103 103),Z300,Z300⟩,⟨Z1309,(R Z6468 u88 88),Z1309,Z1309⟩,⟨Z2240,(R (R (R Z7461 u16 16) u80 80) u104 104),Z2240,Z2240⟩,Z3319⟩,⟨⟨Z504,(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124),Z504,Z504⟩,⟨(R u93 Z1486 93),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2440,(R Z7634 u88 88),Z2440,Z2440⟩,Z3620⟩,⟨⟨Z883,Z5954,Z883,Z883⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6873 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2649 u60 60),(R Z7772 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5111,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1167,Z1167⟩,⟨Z2050,(R (R Z7404 u16 16) u80 80),Z2050,Z2050⟩,Z2978⟩,⟨⟨(R Z349 u103 103),(R (R Z5451 u60 60) u124 124),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1349,Z6520,Z1349,Z1349⟩,⟨(R u76 Z2283 76),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3382⟩,⟨⟨(R u76 Z547 76),(R (R Z5690 u60 60) u124 124),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1503 29),Z6801,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7661 u88 88) u104 104),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3690⟩,⟨⟨Z982,Z5992,Z982,Z982⟩,⟨(R Z1789 u33 33),(R (R (R Z7070 u16 16) u80 80) u88 88),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2745,(R (R Z7807 u64 64) u104 104),Z2745,Z2745⟩,(R (R Z4760 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5149 u39 39) u103 103),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u20 Z1202 20),(R (R Z6342 u16 16) u80 80),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2152,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2152,Z2152⟩,Z3041⟩,⟨⟨(R Z379 u16 16),(R (R Z5500 u60 60) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1380,Z6594,Z1380,Z1380⟩,⟨(R u109 Z2324 109),(R Z7505 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3455⟩,⟨⟨(R u76 Z611 76),Z5748,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1535 93),(R Z6823 u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2550 113),(R (R Z7686 u64 64) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3763⟩,⟨⟨(R u20 Z1000 20),Z6046,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1825,(R Z7145 u104 104),Z1825,Z1825⟩,Z2787,Z4811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4862,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),Z6142,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1859,(R (R (R Z7295 u16 16) u80 80) u88 88),Z1859,Z1859⟩,Z2852⟩,⟨⟨Z281,(R (R Z5244 u60 60) u124 124),Z281,Z281⟩,⟨(R u29 Z1255 29),Z6426,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2198,(R (R Z7448 u16 16) u80 80),Z2198,Z2198⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z481 u12 12),(R (R Z5578 u60 60) u124 124),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u76 Z1442 76),(R (R Z6733 u16 16) u80 80),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2365 109),(R Z7572 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3566⟩,⟨⟨(R Z721 u80 80),(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1627 u16 16),(R Z6856 u104 104),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2602 113),(R Z7741 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3827⟩⟩,⟨⟨⟨Z87,Z5062,Z87,Z87⟩,⟨Z1139,(R Z6248 u88 88),Z1139,Z1139⟩,⟨(R u102 Z1968 102),(R Z7362 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u113 Z2928 113)⟩,⟨⟨Z314,(R (R Z5304 u60 60) u124 124),Z314,Z314⟩,⟨Z1323,(R Z6478 u88 88),Z1323,Z1323⟩,⟨Z2247,(R (R (R Z7465 u16 16) u80 80) u104 104),Z2247,Z2247⟩,Z3325⟩,⟨⟨Z524,(R (R Z5647 u60 60) u124 124),Z524,Z524⟩,⟨(R u93 Z1490 93),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7639 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3637⟩,⟨⟨Z927,Z5966,Z927,Z927⟩,⟨(R (R Z1734 u33 33) u38 38),(R (R Z6932 u16 16) u80 80),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7778,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5123,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1186,(R (R Z6310 u16 16) u80 80),Z1186,Z1186⟩,⟨Z2083,(R (R Z7409 u16 16) u80 80),Z2083,Z2083⟩,Z2991⟩,⟨⟨Z353,(R (R Z5461 u60 60) u124 124),Z353,Z353⟩,⟨Z1355,(R Z6540 u104 104),Z1355,Z1355⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7486 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3395⟩,⟨⟨Z556,(R (R Z5702 u60 60) u124 124),Z556,Z556⟩,⟨(R u29 Z1507 29),Z6807,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),(R (R Z7665 u88 88) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3722⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R Z6000 u104 104),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7080 u16 16) u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u102 Z2763 102),(R (R Z7814 u64 64) u104 104),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z4773⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5168 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1206 20),Z6350,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2164,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2164,Z2164⟩,(R Z3049 u124 124)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5518 u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1391,(R Z6614 u104 104),Z1391,Z1391⟩,⟨Z2329,(R (R Z7511 u64 64) u88 88),Z2329,Z2329⟩,Z3462⟩,⟨⟨(R u76 Z615 76),(R (R (R (R Z5765 u39 39) u60 60) u103 103) u124 124),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1554 29),Z6830,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2554 113),Z7694,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3771⟩,⟨⟨(R u20 Z1004 20),Z6062,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1829,Z7174,Z1829,Z1829⟩,(R Z2810 u39 39),(R (R Z4823 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25272 ok25272)
