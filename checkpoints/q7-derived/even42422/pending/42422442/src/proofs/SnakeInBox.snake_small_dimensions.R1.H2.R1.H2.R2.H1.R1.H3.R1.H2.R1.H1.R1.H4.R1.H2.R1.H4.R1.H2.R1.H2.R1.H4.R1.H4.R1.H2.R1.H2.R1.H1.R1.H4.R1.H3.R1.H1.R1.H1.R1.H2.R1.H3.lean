import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s30218 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 11543314476) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412161093) (lf 16846225512) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908965) (lf 140748495257636) (lf 1908965) (lf 1908965))) (node (node (lf 1188963496369373188) (lf 918829986595848227) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 90673421238059478307651596) (lf 117659958689846) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449747471) (lf 138004547862576) (lf 7449747471) (lf 7449747471)) (node (lf 16443547829) (lf 1153030364848504880) (lf 16443547829) (lf 16443547829))) (node (node (lf 10134659219) (lf 116558433779736) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 1130537656016338952) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 1062977065811017832) (lf 53332287348821) (lf 53332287348821)) (lf 2105473)) (node (node (lf 7896026205551422750854) (lf 123155906297886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 698140415546802196) (lf 1564827) (lf 1564827)) (node (lf 1925349) (lf 135249326424076) (lf 1925349) (lf 1925349)) (lf 3457327))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 7896026214343152943150) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 126458200121538) (lf 882795697320525860) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906676941) (lf 129754720993336) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624254603) (lf 112163272884296) (lf 13624254603) (lf 13624254603)) (node (lf 34637770711055) (lf 1144026463994478664) (lf 34637770711055) (lf 34637770711055)) (node (lf 14295916691) (lf 891820488761327684) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 8560181070686570725444) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108257235091) (lf 7527046286976412385308) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 137998104920076) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 9445399573259522048008) (lf 15101272277) (lf 15101272277)) (lf 3219847)) (node (node (lf 101715094462613) (lf 1008901985317683246) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559213) (lf 972862741596012564) (lf 12953559213) (lf 12953559213)) (node (lf 7852630117) (lf 9445669792535699652622) (lf 7852630117) (lf 7852630117)) (lf 3277113))) (node (node (node (lf 11074084997) (lf 13087522846) (lf 11074084997) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 123156980039726) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874309) (lf 137999849750566) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960233) (lf 118761215164496) (lf 16040960233) (lf 16040960233))) (node (node (lf 13758472325) (lf 7084252369413516525592) (lf 13758472325) (lf 13758472325)) (node (lf 167130062790702) (lf 698134917183275016) (lf 167130062790702) (lf 167130062790702)) (node (lf 134704470204565) (lf 936857584546742342) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577798361) (lf 9445705852119044259910) (lf 16577798361) (lf 16577798361))) (node (node (lf 7822230220957885309074) (lf 8265006121918684200988) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1405158271937331224) (lf 1098963530625744908) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 794653) (lf 9445480638052814864392) (lf 794653) (lf 794653)) (lf 3244301)) (node (node (lf 1269907) (lf 12886278208) (lf 1269907) (lf 1269907)) (node (lf 8523341855) (lf 1130504671606538262) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 7305793440084505690132) (lf 1892455) (lf 1892455)) (lf 3162439))) (node (node (node (lf 4764852231) (lf 783720897659125804) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279962468488) (lf 7896125296833490157620) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928551661581) (lf 1098969578946330662) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986913395) (lf 140753998184566) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745353871) (lf 94568200896536) (lf 11745353871) (lf 11745353871)) (node (lf 93089501971846011145191444) (lf 828747552714588168) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804250415303) (lf 1130531063778312272) (lf 135804250415303) (lf 135804250415303)) (lf 1108019664322756792)) (node (node (lf 118208171548823) (lf 8264925058224903012382) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622745) (lf 1130504671069667342) (lf 12416622745) (lf 12416622745)) (node (lf 1153045214564909264) (lf 7969885227341442498568) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3490079)) (node (node (lf 999886538786652302) (lf 7527055302971760164908) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806492703664705601584) (lf 16845668388) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16040911047) (lf 7305739397988488773654) (lf 16040911047) (lf 16040911047)) (lf 3539297)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342709) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 9371864818334892130348) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943859833552900) (lf 16846274670) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449976939) (lf 140748629475366) (lf 7449976939) (lf 7449976939))) (node (node (lf 1188989885655097350) (lf 11678277678) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 130303739076749) (lf 12885491776) (lf 130303739076749) (lf 130303739076749)) (node (lf 183625824469006) (lf 882806692436803640) (lf 183625824469006) (lf 183625824469006)) (node (lf 2023543) (lf 7305793459875714990136) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 139648178307096) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 1130481581190922252) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348761) (lf 1099005862830047336) (lf 53332287348761) (lf 53332287348761)) (lf 17249067233)) (node (node (lf 48929945346069) (lf 819749701456150572) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056371) (lf 1130493676355878932) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 9445669791436188024844) (lf 1925351) (lf 1925351)) (lf 3211569))) (node (node (node (lf 872488965) (lf 3178881) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 7527136368864564609070) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 972867689868099620) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 108864805060676) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 13691805772) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 15033172040) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 972885282054144068) (lf 1744981) (lf 1744981)) (node (lf 140204310421687) (lf 9076734940747651481668) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 86321931657349) (lf 95667980976156) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 891797947766325260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 8559964864919107715080) (lf 1827027) (lf 1827027)) (lf 3350935)) (node (node (lf 101715094446217) (lf 98967321378868) (lf 101715094446217) (lf 101715094446217)) (node (lf 12684992669) (lf 1130533258775068692) (lf 12684992669) (lf 12684992669)) (node (lf 7852564517) (lf 9932505108) (lf 7852564517) (lf 7852564517)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 95668786454574) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402149) (lf 7896026217641687826484) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 891803996086911014) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927441) (lf 127557845188696) (lf 16040927441) (lf 16040927441))) (node (node (lf 95118293049477) (lf 8264852997332330070040) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 698139315229851656) (lf 12282405043) (lf 12282405043)) (node (lf 1098995421161226388) (lf 1044943975603830854) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248985305) (lf 9445831952908610863174) (lf 17248985305) (lf 17248985305))) (node (node (lf 1237015) (lf 7822338307344378200092) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 1153006726154289164) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321431) (lf 1152996279987863560) (lf 15101321431) (lf 15101321431)) (lf 3277077)) (node (node (lf 103364630364308) (lf 1376328) (lf 103364630364308) (lf 103364630364308)) (node (lf 17114341567) (lf 1130512368188047382) (lf 17114341567) (lf 17114341567)) (node (lf 7047274535) (lf 9445831925420820168724) (lf 7047274535) (lf 7047274535)) (lf 3457359))) (node (node (node (lf 9597689991) (lf 878307491996762156) (lf 9597689991) (lf 9597689991)) (node (lf 11745468587) (lf 116560312827956) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 1153059504457252902) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880243) (lf 7231952430489609371686) (lf 16577880243) (lf 16577880243))) (node (node (lf 9597722761) (lf 98966247473176) (lf 9597722761) (lf 9597722761)) (node (lf 101716973740181) (lf 891797947497889800) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 1130534362313244752) (lf 118211661586583) (lf 118211661586583)) (lf 2056435)) (node (node (lf 100615985488019) (lf 819741998432305182) (lf 100615985488019) (lf 100615985488019)) (node (lf 7084382990303170461848) (lf 1130512367651176462) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 140752589619408) (lf 9076734907762302648328) (lf 140752589619408) (lf 140752589619408)) (lf 3227941)) (node (node (lf 303139) (lf 810742495758942252) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 2056240) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15503777959) (lf 9445615753738217619478) (lf 15503777959) (lf 15503777959)) (lf 3178857)))) (node (node (node (node (lf 1335429) (lf 3342711) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 117659287601196) (lf 125905692565637) (lf 125905692565637)) (node (lf 954875284410613892) (lf 17181139072) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9224444023324234301610) (lf 13959299120) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 92919001325703) (lf 1144009971319988270) (lf 92919001325703) (lf 92919001325703)) (node (lf 1062952877763674252) (lf 8265096213702441074752) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510223437) (lf 936849887965347896) (lf 6510223437) (lf 6510223437)) (node (lf 13798732086116386390102) (lf 9445615772429915291704) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 29139004465171) (lf 7895918118056491204636) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508503) (lf 1130485979237498892) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972287513) (lf 1099008061853302892) (lf 48933972287513) (lf 48933972287513)) (lf 141304358772929)) (node (node (lf 48929945329673) (lf 1008900885806055468) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150015983770) (lf 828747553519894548) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990891) (lf 91268994875406) (lf 1990891) (lf 1990891)) (lf 3424565))) (node (node (node (lf 1409392645) (lf 783715955829489692) (lf 1409392645) (lf 1409392645)) (node (lf 100616656707719) (lf 963865983540854830) (lf 100616656707719) (lf 100616656707719)) (node (lf 40136939708425) (lf 1062939682415673380) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718443) (lf 135253084520516) (lf 17114718443) (lf 17114718443))) (node (node (lf 9887797121270128132100) (lf 1008923977362178134) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 855780147877691534) (lf 123158993305676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 1062957274601717828) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372058511608756486326) (lf 8781695121958818873412) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117108257235077) (lf 7822230220953321111580) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651826838) (lf 972862741059141644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 108860778528776) (lf 1728715) (lf 1728715)) (lf 3383707)) (node (node (lf 828746454143238280) (lf 12080971828) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592303) (lf 1130538756333289492) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 114359142055956) (lf 15638241445) (lf 15638241445)) (lf 3506497))) (node (node (node (lf 7231862348606289805445) (lf 105564391891008) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716168319113) (lf 8265006135112823734324) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745161) (lf 972868789379727398) (lf 57730333745161) (lf 57730333745161)) (node (lf 17248919761) (lf 135255500439656) (lf 17248919761) (lf 17248919761))) (node (node (lf 7527046286980775231620) (lf 864783497632940056) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308953267) (lf 10402988040) (lf 16308953267) (lf 16308953267)) (node (lf 48934106488855) (lf 1071965573368102982) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443449529) (lf 9076843033735778336848) (lf 16443449529) (lf 16443449529))) (node (node (lf 30238650327059) (lf 117658213859356) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526455) (lf 10403037198) (lf 12953526455) (lf 12953526455)) (node (lf 14967038111) (lf 8560117987306438590472) (lf 14967038111) (lf 14967038111)) (lf 3375385)) (node (node (lf 1288063580368977934) (lf 14228455508) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12819226783) (lf 1130531059885998102) (lf 12819226783) (lf 12819226783)) (node (lf 7986798663) (lf 114359276273686) (lf 7986798663) (lf 7986798663)) (lf 3490135))) (node (node (node (lf 10134610055) (lf 918841537910636588) (lf 10134610055) (lf 10134610055)) (node (lf 15772016811) (lf 7527136373262611120182) (lf 15772016811) (lf 15772016811)) (node (lf 130305886822541) (lf 108862053597232) (lf 130305886822541) (lf 130305886822541)) (node (lf 1675403390463279188) (lf 8781623047872106397734) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 9530605704) (lf 864774696171208728) (lf 9530605704) (lf 9530605704)) (node (lf 103916265447573) (lf 972862740790706184) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 1153035864219058256) (lf 135804116066455) (lf 135804116066455)) (lf 1720445434923499582)) (node (node (lf 118208171532423) (lf 105563719991326) (lf 118208171532423) (lf 118208171532423)) (node (lf 1414164371881738282) (lf 1130522263255973902) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 827427) (lf 9076842994153359736840) (lf 827427) (lf 827427)) (lf 3162407)) (node (node (lf 1400995) (lf 98967589650476) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 16845930564) (lf 1597507) (lf 1597507)) (node (lf 197919140266084) (lf 9445705825730765193238) (lf 197919140266084) (lf 197919140266084)) (lf 3309929)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 7527082325669036064814) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 90170355744804) (lf 1630279) (lf 1630279)) (node (lf 1639370194458083372) (lf 107764488110136) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 11342651529) (lf 1008913531800387648) (lf 11342651529) (lf 11342651529)) (node (lf 26941189316623) (lf 123158187999296) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712333) (lf 1130533261190987832) (lf 1712333) (lf 1712333)) (node (lf 16577880247) (lf 8560226100085774745656) (lf 16577880247) (lf 16577880247))) (node (node (lf 46732801187861) (lf 92369446305820) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 1130493675819008012) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384981) (lf 1130538762373087342) (lf 14564384981) (lf 14564384981)) (lf 17248821441)) (node (node (lf 10330573028832560988180) (lf 95668786495534) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575901) (lf 891797948303196180) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 135249460641806) (lf 7315726437) (lf 7315726437)) (lf 3473719))) (node (node (node (lf 4630683653) (lf 774708756708950046) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 112161863598126) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745223) (lf 1130537657895387172) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114718383) (lf 127556637229126) (lf 17114718383) (lf 17114718383))) (node (node (lf 95118293049483) (lf 17046986878) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 139652204838996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 117112149942421) (lf 1130537660042870852) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896633) (lf 7969930297422576746566) (lf 16577896633) (lf 16577896633))) (node (node (lf 117110136348821) (lf 9371756723147742019612) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772813337) (lf 1062934733606715404) (lf 31339772813337) (lf 31339772813337)) (node (lf 1663131) (lf 130851011411976) (lf 1663131) (lf 1663131)) (lf 3260681)) (node (node (lf 972878684850667656) (lf 12215189558) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228309023) (lf 747682760361295894) (lf 4228309023) (lf 4228309023)) (node (lf 16443547845) (lf 882786895388868628) (lf 16443547845) (lf 16443547845)) (lf 3195205))) (node (node (node (lf 2617319431) (lf 1376419) (lf 2617319431) (lf 2617319431)) (node (lf 828755251310133384) (lf 963869282075738164) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679437) (lf 1062940781927301158) (lf 1679437) (lf 1679437)) (node (lf 140753462198480) (lf 135255903092846) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10671480971) (lf 11275534360) (lf 10671480971) (lf 10671480971)) (node (lf 31339638464533) (lf 747682759421771784) (lf 31339638464533) (lf 31339638464533)) (node (lf 1540295949653041174) (lf 1153059506604736582) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 15638143161) (lf 9445804941206451241048) (lf 15638143161) (lf 15638143161))) (node (node (lf 100615582834835) (lf 92369580523550) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288703145) (lf 747682759824424974) (lf 106115288703145) (lf 106115288703145)) (node (lf 8657838169) (lf 8560172030501967134728) (lf 8657838169) (lf 8657838169)) (lf 3359007)) (node (node (lf 1288063580368977934) (lf 1144037461929738336) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 70922862534705) (lf 1098963531296833558) (lf 70922862534705) (lf 70922862534705)) (node (lf 16577798375) (lf 130851950936086) (lf 16577798375) (lf 16577798375)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 864786796906020910) (lf 13355901063) (lf 13355901063)) (node (lf 26941055082509) (lf 112162400469046) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 138003205521456) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662549) (lf 936856480001851440) (lf 16443662549) (lf 16443662549))) (node (node (lf 13959807112) (lf 8265006119719660945432) (lf 13959807112) (lf 13959807112)) (node (lf 103915996881045) (lf 1130533257969762312) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076770979996205891734) (lf 1071975468972752984) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445881521099734106302)) (node (node (lf 7895918115861830975622) (lf 112160789856286) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548443) (lf 1130533258372415502) (lf 1548443) (lf 1548443)) (node (lf 942187) (lf 81373255860236) (lf 942187) (lf 942187)) (lf 3309863)) (node (node (lf 10773348927599370608674) (lf 100067101294636) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1630403) (lf 16846028880) (lf 1630403) (lf 1630403)) (node (lf 197919140249672) (lf 114360215797796) (lf 197919140249672) (lf 197919140249672)) (lf 3260781))))) (node (node (node (node (node (lf 90119) (lf 3195253) (lf 90119) (lf 90119)) (node (lf 95119098552453) (lf 1144008871808401452) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115943860034904130) (lf 15838961772) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241449) (lf 11140464678) (lf 15638241449) (lf 15638241449))) (node (node (lf 9740205143286557491204) (lf 918829992434565166) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 95119232770189) (lf 123157516910646) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449665551) (lf 130852286480432) (lf 7449665551) (lf 7449665551)) (node (lf 16443416757) (lf 972891874627551280) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013707411) (lf 8265105198911463276568) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 1107970729612066824) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603593) (lf 1130533264412213352) (lf 48934106603593) (lf 48934106603593)) (lf 70927023611969)) (node (node (lf 1253401) (lf 139648580960286) (lf 1253401) (lf 1253401)) (node (lf 2056383) (lf 1130485979774369812) (lf 2056383) (lf 2056383)) (node (lf 1990885) (lf 9445561705045130936332) (lf 1990885) (lf 1990885)) (lf 3506479))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109418018) (lf 8264961095818015064110) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 117661100425350) (lf 1130511269615927332) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906676909) (lf 130854232637496) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 1335368) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 14227767368) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 1130512371275055172) (lf 16309215443) (lf 16309215443)) (node (lf 16577781943) (lf 8781541999571487998020) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626131) (lf 7895981168451274506268) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669479) (lf 828747552983023628) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368537) (lf 82472499068936) (lf 14564368537) (lf 14564368537)) (lf 3260675)) (node (node (lf 119307280507029) (lf 11678318638) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953559197) (lf 1130522263658627092) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 9445705821332718682126) (lf 7315693637) (lf 7315693637)) (lf 3359035))) (node (node (node (lf 13221568645) (lf 94569275613228) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 139649654702126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 1130504672680280102) (lf 44535120437257) (lf 44535120437257)) (node (lf 17248936173) (lf 127557308317776) (lf 17248936173) (lf 17248936173))) (node (node (lf 11611119757) (lf 702645109585575960) (lf 11611119757) (lf 11611119757)) (node (lf 167130062790700) (lf 1130480481410842632) (lf 167130062790700) (lf 167130062790700)) (node (lf 1098997070630109380) (lf 1130517868967493702) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577798329) (lf 8781695123058330501190) (lf 16577798329) (lf 16577798329))) (node (node (lf 7822230218758660702340) (lf 105563585773596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1405158271937314840) (lf 1130537656284774412) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 696397) (lf 882780298319101960) (lf 696397) (lf 696397)) (lf 3293453)) (node (node (lf 1269899) (lf 1144019869743693888) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 882790749182656534) (lf 12953575607) (lf 12953575607)) (node (lf 7449944167) (lf 9076680871163843870740) (lf 7449944167) (lf 7449944167)) (lf 3260743))) (node (node (node (lf 2617434119) (lf 878297596391964716) (lf 2617434119) (lf 2617434119)) (node (lf 1044936279962452104) (lf 8265060178308352278580) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912724082885) (lf 1130537658029604902) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577896691) (lf 9445615761434799013924) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938911371) (lf 6715398552731947221016) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 1130504670667014152) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 1062963871671484496) (lf 119311441649815) (lf 119311441649815)) (lf 1153056760108089528)) (node (node (lf 100615582834823) (lf 95668115193886) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526441) (lf 882790748645785614) (lf 12953526441) (lf 12953526441)) (node (lf 123709958062288) (lf 8560181037701221892104) (lf 123709958062288) (lf 123709958062288)) (lf 3522847)) (node (node (lf 999903581552459926) (lf 7822203208151649861676) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806492703664705568816) (lf 11141341222) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16040911015) (lf 8560117995003019984918) (lf 16040911015) (lf 16040911015)) (lf 3162467)))) (node (node (node (node (lf 1106053) (lf 3162487) (lf 1106053) (lf 1106053)) (node (lf 125905424130181) (lf 7896161321232462676012) (lf 125905424130181) (lf 125905424130181)) (node (lf 125908377247941) (lf 16846323828) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040960235) (lf 12348489776) (lf 16040960235) (lf 16040960235))) (node (node (lf 1188989885655097348) (lf 13087653934) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 846771849111306380) (lf 7896125303430559924288) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1504262754050555918) (lf 1130511270958104632) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 69826975260759) (lf 7674728341350577111096) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7748434236364146507923) (lf 6346391615862070296604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 698139315498287116) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 1130538761970434152) (lf 48934106505241) (lf 48934106505241)) (lf 17249067201)) (node (node (lf 31337759301641) (lf 94569274867756) (lf 31337759301641) (lf 31337759301641)) (node (lf 1400987) (lf 747682760227078164) (lf 1400987) (lf 1400987)) (node (lf 1990887) (lf 9445705820233207054348) (lf 1990887) (lf 1990887)) (lf 3244337))) (node (node (node (lf 1409359877) (lf 3211649) (lf 1409359877) (lf 1409359877)) (node (lf 100617059377319) (lf 105564793733166) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453701) (lf 1130522264732368932) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523735147) (lf 114362363281476) (lf 8523735147) (lf 8523735147))) (node (node (lf 42333143932939) (lf 963886881576763476) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403384971407) (lf 17046683720) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610181) (lf 1130522266879852612) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310323415) (lf 9445669822222513602628) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99516339658901) (lf 7084360458003596869660) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925158) (lf 1130512367516958732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 9445408580458776805384) (lf 1827019) (lf 1827019)) (lf 3449251)) (node (node (lf 119307280490633) (lf 954862088324022324) (lf 119307280490633) (lf 119307280490633)) (node (lf 864795044384964764) (lf 1071941933398343700) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6778560549) (lf 101165002326036) (lf 6778560549) (lf 6778560549)) (lf 3375425))) (node (node (node (lf 11074183301) (lf 107214062026798) (lf 11074183301) (lf 11074183301)) (node (lf 101716168335497) (lf 100067638165556) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333810761) (lf 1130512369261789222) (lf 57730333810761) (lf 57730333810761)) (node (lf 17248936145) (lf 135254426697816) (lf 17248936145) (lf 17248936145))) (node (node (lf 112710479093893) (lf 86871619387416) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 1130484879457419272) (lf 12148170899) (lf 12148170899)) (node (lf 1098997070629994644) (lf 1130531063107223622) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17248985273) (lf 8560262142076933308496) (lf 17248985273) (lf 17248985273))) (node (node (lf 30238650343447) (lf 112160655638556) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639157) (lf 698139315632504846) (lf 12416639157) (lf 12416639157)) (node (lf 17114603743) (lf 7231952413996934955016) (lf 17114603743) (lf 17114603743)) (lf 3162391)) (node (node (lf 103364630364300) (lf 139649252048968) (lf 103364630364300) (lf 103364630364300)) (node (lf 12819292335) (lf 936833944711200790) (lf 12819292335) (lf 12819292335)) (node (lf 7986864231) (lf 101165136543766) (lf 7986864231) (lf 7986864231)) (lf 3539279))) (node (node (node (lf 10134560903) (lf 94568939323436) (lf 10134560903) (lf 10134560903)) (node (lf 11611234443) (lf 117659824472116) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323589) (lf 138001057775664) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224480056519836713138) (lf 9445615762534310641702) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14026924173) (lf 7084369463003828371480) (lf 14026924173) (lf 14026924173)) (node (lf 99517816152213) (lf 1130512367248523272) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164759) (lf 1098992668690514000) (lf 135804116164759) (lf 135804116164759)) (lf 2056427)) (node (node (lf 118208171532435) (lf 7527091324072197799966) (lf 118208171532435) (lf 118208171532435)) (node (lf 499763) (lf 936833944174329870) (lf 499763) (lf 499763)) (node (lf 843877) (lf 9445669789237164769288) (lf 843877) (lf 843877)) (lf 3260709)) (node (node (lf 319523) (lf 7527082324569524437036) (lf 319523) (lf 319523)) (node (lf 140750441922748) (lf 12349300792) (lf 140750441922748) (lf 140750441922748)) (node (lf 9076870068535266164902) (lf 7969885235038023893014) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211625)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 123156845821996) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026932878448541828) (lf 17181925504) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941613) (lf 15838576688) (lf 1941613) (lf 1941613))) (node (node (lf 10268778629) (lf 12080930868) (lf 10268778629) (lf 10268778629)) (node (lf 8707709974640019669132) (lf 116561118134336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 1130517868027969592) (lf 6510223433) (lf 6510223433)) (node (lf 13798700558169410289718) (lf 7674737348549831868472) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 29139004497941) (lf 86871887822876) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633258007) (lf 10403020812) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287234073) (lf 1130537662727225452) (lf 53332287234073) (lf 53332287234073)) (lf 2105569)) (node (node (lf 48932092846101) (lf 11544100908) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548349) (lf 1130504671472320532) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 9529851918) (lf 1925283) (lf 1925283)) (lf 3359031))) (node (node (node (lf 2483134469) (lf 878297595318222876) (lf 2483134469) (lf 2483134469)) (node (lf 127005875314855) (lf 1008901980485648430) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852103) (lf 1130533259848810532) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943791) (lf 140750642741316) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537246859) (lf 14362894422) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664260774) (lf 139651667968076) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530437) (lf 1130533261996294212) (lf 119311307530437) (lf 119311307530437)) (node (lf 17249001717) (lf 9076843027138708570180) (lf 17249001717) (lf 17249001717))) (node (node (lf 117110136316053) (lf 7896017197248293535772) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653868811560468630) (lf 1130522263121756172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 114358336749576) (lf 2056403) (lf 2056403)) (lf 3178761)) (node (node (lf 972861642219094152) (lf 864791195288076342) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592287) (lf 16845553686) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 127553281785876) (lf 16443613413) (lf 16443613413)) (lf 3522881))) (node (node (node (lf 1105927) (lf 11275624520) (lf 1105927) (lf 1105927)) (node (lf 128105521160357) (lf 105565196386356) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772262603) (lf 1130522264866586662) (lf 15772262603) (lf 15772262603)) (node (lf 17248886993) (lf 140753058660456) (lf 17248886993) (lf 17248886993))) (node (node (lf 1171471) (lf 92369177870360) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 16845438984) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254295) (lf 1130534361642156102) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248887001) (lf 9445804936808404729936) (lf 17248887001) (lf 17248887001))) (node (node (lf 47832447049751) (lf 123155772080156) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107875993) (lf 16845488142) (lf 101717107875993) (lf 101717107875993)) (node (lf 17114587295) (lf 7305793433487435923464) (lf 17114587295) (lf 17114587295)) (lf 3408153)) (node (node (lf 157232243326990) (lf 1008923975550238806) (lf 157232243326990) (lf 157232243326990)) (node (lf 17114325167) (lf 1130533258909286422) (lf 17114325167) (lf 17114325167)) (node (lf 7986798631) (lf 118757322850326) (lf 7986798631) (lf 7986798631)) (lf 3539287))) (node (node (node (lf 11208351879) (lf 11544059948) (lf 11208351879) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 105565330604086) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062963875027697860) (lf 138001997414448) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1675403390463148084) (lf 9445705834526858215462) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 114358739894408) (lf 7527136356769936703512) (lf 114358739894408) (lf 114358739894408)) (node (lf 101716973625493) (lf 1130522262853320712) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 1044953871208480856) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1720445434923434046)) (node (node (lf 118209782210711) (lf 963857187447832606) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 1044920335231418382) (lf 1564861) (lf 1564861)) (node (lf 876647) (lf 9445795890026731372552) (lf 876647) (lf 876647)) (lf 3211559)) (node (node (lf 1466531) (lf 9371756731943835041836) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 13288824902) (lf 565315) (lf 565315)) (node (lf 1621353597059760200) (lf 11006246948) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3342697)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 98967723868206) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5839069255) (lf 137999715532836) (lf 5839069255) (lf 5839069255)) (node (lf 15906726093) (lf 108863999754296) (lf 15906726093) (lf 15906726093))) (node (node (lf 756688309476966532) (lf 12886237248) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026184060967) (lf 139650862661696) (lf 61026184060967) (lf 61026184060967)) (node (lf 1843409) (lf 1130534360702631992) (lf 1843409) (lf 1843409)) (node (lf 17114783975) (lf 9445669815625443835960) (lf 17114783975) (lf 17114783975))) (node (node (lf 83418980840614172431630340) (lf 963862689703706652) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 747682759690207244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441764505) (lf 1130538762775740532) (lf 119311441764505) (lf 119311441764505)) (lf 3162371)) (node (node (lf 10330573028832560988168) (lf 918829992770109486) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4094074925) (lf 1130512368053829652) (lf 4094074925) (lf 4094074925)) (node (lf 7852597349) (lf 140747018862606) (lf 7852597349) (lf 7852597349)) (lf 3506487))) (node (node (node (lf 4630814725) (lf 878296495940796446) (lf 4630814725) (lf 4630814725)) (node (lf 127005338427527) (lf 116559910174766) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933166964745) (lf 1130538757407031332) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203773485231) (lf 130855172161606) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112710479093899) (lf 5829873772398985314328) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 123159664394326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771141) (lf 1107993270875504708) (lf 134704738771141) (lf 134704738771141)) (node (lf 17249001705) (lf 8560226107782356140102) (lf 17249001705) (lf 17249001705))) (node (node (lf 117110136283269) (lf 7896026204447548293148) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558553) (lf 1130533258238197772) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126021966727823514) (lf 135249057988616) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3293449)) (node (node (lf 972878684850651272) (lf 105564391145536) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8523341879) (lf 1130494776001740822) (lf 8523341879) (lf 8523341879)) (node (lf 16443547813) (lf 7231952420594004721684) (lf 16443547813) (lf 16443547813)) (lf 3227973))) (node (node (node (lf 4764803079) (lf 1597608) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962468516) (lf 12080185396) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928820162629) (lf 1130533259983028262) (lf 59928820162629) (lf 59928820162629)) (node (lf 140753462165712) (lf 140753461313646) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 11745222795) (lf 1144006674530418712) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864357) (lf 1130494775062216712) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104419557713690646) (lf 972891879123910736) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1153056760913527000) (lf 9445831962804215513176) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 118207768879251) (lf 11275583518) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526453) (lf 1130494775464869902) (lf 12953526453) (lf 12953526453)) (node (lf 8657838161) (lf 9076680864566774104072) (lf 8657838161) (lf 8657838161)) (lf 3408159)) (node (node (lf 105014031999119) (lf 17047027838) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806208975238779568176) (lf 1130537656955863062) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638257863) (lf 134150485868566) (lf 15638257863) (lf 15638257863)) (lf 3375457))) (node (node (node (lf 13356032135) (lf 878307492130979886) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416805) (lf 7896161326730020814902) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062963875027648652) (lf 127553751547952) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16443662517) (lf 1153029265336860720) (lf 16443662517) (lf 16443662517))) (node (node (lf 13959790728) (lf 105563317338136) (lf 13959790728) (lf 13959790728)) (node (lf 134702859460773) (lf 1071941932593037320) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061472918) (lf 1130534362850115672) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445881521099733975230)) (node (node (lf 7896026205551489900690) (lf 116558836432926) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056381) (lf 1071941932995690510) (lf 2056381) (lf 2056381)) (node (lf 942115) (lf 90169349013516) (lf 942115) (lf 942115)) (lf 3326247)) (node (node (lf 10773348923200854310916) (lf 105564659515436) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663171) (lf 14496784472) (lf 1663171) (lf 1663171)) (node (lf 1908967) (lf 129753378816036) (lf 1908967) (lf 1908967)) (lf 3309933))))) (node (node (node (node (node (lf 155659) (lf 3228021) (lf 155659) (lf 155659)) (node (lf 125905692598437) (lf 7822338316140471222316) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 16846258284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241449) (lf 130853024677926) (lf 15638241449) (lf 15638241449))) (node (node (lf 1188989884648439812) (lf 918829986596020270) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 130303739125925) (lf 139650191573046) (lf 130303739125925) (lf 130303739125925)) (node (lf 183625824469062) (lf 138004682096688) (lf 183625824469062) (lf 183625824469062)) (node (lf 134705544077493) (lf 1153035862406725680) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14161191059) (lf 117657945423896) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1130538755527983112) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603545) (lf 1071984265065775208) (lf 48934106603545) (lf 48934106603545)) (lf 211114890608736)) (node (node (lf 13745439023113) (lf 783720904437121068) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466539) (lf 16845537300) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 9445624755439914237964) (lf 1876163) (lf 1876163)) (lf 3522863))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 100067235512366) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126457193447558) (lf 891802896575283236) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906480301) (lf 135252279214136) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624270987) (lf 1597512) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 14362001480) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 936856485035114564) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 9445624786226239815748) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670547) (lf 94568469331996) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968418967) (lf 882790748511567884) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101272217) (lf 7231799291609604079624) (lf 15101272217) (lf 15101272217)) (lf 3285391)) (node (node (lf 101715094462601) (lf 819754099502661684) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058221) (lf 1044920335634071572) (lf 12685058221) (lf 12685058221)) (node (lf 7315693605) (lf 90169885884436) (lf 7315693605) (lf 7315693605)) (lf 3391803))) (node (node (node (lf 10000375941) (lf 107213927809068) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335525) (lf 819754093060210740) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745221) (lf 882796796832153638) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960209) (lf 135253889826896) (lf 16040960209) (lf 16040960209))) (node (node (lf 13758603405) (lf 7895909108658213191704) (lf 13758603405) (lf 13758603405)) (node (lf 1466419) (lf 698136016694919176) (lf 1466419) (lf 1466419)) (node (lf 972894631594852500) (lf 972886381565771846) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577667257) (lf 9445795924111591833670) (lf 16577667257) (lf 16577667257))) (node (node (lf 7822230220957683957892) (lf 918820090991411228) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288719541) (lf 1107970729880502284) (lf 106115288719541) (lf 106115288719541)) (node (lf 696349) (lf 891787497708060680) (lf 696349) (lf 696349)) (lf 3162383)) (node (node (lf 1286173) (lf 112161460944968) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 1130511268676403222) (lf 12953575599) (lf 12953575599)) (node (lf 7986815079) (lf 9445615752638705991700) (lf 7986815079) (lf 7986815079)) (lf 3293511))) (node (node (node (lf 4764917767) (lf 810742501865848876) (lf 4764917767) (lf 4764917767)) (node (lf 1400875) (lf 112162266251316) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1107976778201088038) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443662515) (lf 9445624768634053771300) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911367) (lf 95667712540696) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337364) (lf 882790748243132424) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415255) (lf 1130533262801600592) (lf 135804250415255) (lf 135804250415255)) (lf 1153055660596461752)) (node (node (lf 118207768879239) (lf 9371729702649489375262) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526425) (lf 1130511268139532302) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668568) (lf 9445624753240890982408) (lf 140752589668568) (lf 140752589668568)) (lf 3178789)) (node (node (lf 999903581552459918) (lf 95669054717996) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115624304824) (lf 16845684774) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781959) (lf 7674728322658879438870) (lf 16577781959) (lf 16577781959)) (lf 3195235)))) (node (node (node (node (lf 1138821) (lf 3211639) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 116559775957036) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 16510050422) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040943819) (lf 13153894448) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268778631) (lf 1144009971319816227) (lf 10268778631) (lf 10268778631)) (node (lf 1062952877763674276) (lf 112163071557696) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1712209) (lf 891813891691561016) (lf 1712209) (lf 1712209)) (node (lf 65428660084791) (lf 8560172056890246201400) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1220629) (lf 6420178592157042720796) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 1130484879725854732) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332425) (lf 1071986464089030764) (lf 53332287332425) (lf 53332287332425)) (lf 17249067233)) (node (node (lf 48929945346057) (lf 918828893258481708) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056363) (lf 1130494775867523092) (lf 2056363) (lf 2056363)) (node (lf 1892547) (lf 81373390077966) (lf 1892547) (lf 1892547)) (lf 3309873))) (node (node (node (lf 2483101701) (lf 10939990040) (lf 2483101701) (lf 2483101701)) (node (lf 96218610196615) (lf 9371810776238875213870) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166964805) (lf 1044925283906158628) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438291503) (lf 118760409858116) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 42334217805837) (lf 1008922877850550356) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458746023) (lf 116561923440716) (lf 131404458746023) (lf 131404458746023)) (node (lf 48933972254741) (lf 1044942876092203076) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310323383) (lf 8560262135479863541828) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 117108525703317) (lf 810733699665920028) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925142) (lf 936833944040112140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 101164197019656) (lf 2056415) (lf 2056415)) (lf 3482023)) (node (node (lf 119309428007061) (lf 963869287578779700) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564735) (lf 1130534358286712852) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 107762072190996) (lf 15906709733) (lf 15906709733)) (lf 3408193))) (node (node (node (lf 13221666949) (lf 98967322124340) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160359) (lf 864790089333997620) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852041) (lf 936839992360697894) (lf 48933703852041) (lf 48933703852041)) (node (lf 17248919785) (lf 140751984918616) (lf 17248919785) (lf 17248919785))) (node (node (lf 112711552835717) (lf 810740302104395800) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 698140414741495816) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 1062958374113345606) (lf 1761367) (lf 1761367)) (node (lf 16443580633) (lf 9002983999846767853648) (lf 16443580633) (lf 16443580633))) (node (node (lf 47830836387863) (lf 7896161312436369653788) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288719529) (lf 698140415144149006) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101321375) (lf 7305739390291907379208) (lf 15101321375) (lf 15101321375)) (lf 3277079)) (node (node (lf 846763051944411276) (lf 13691584588) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292319) (lf 1130517865746268182) (lf 12819292319) (lf 12819292319)) (node (lf 7449927751) (lf 107762206408726) (lf 7449927751) (lf 7449927751)) (lf 3359063))) (node (node (node (lf 11208302727) (lf 107213927022636) (lf 11208302727) (lf 11208302727)) (node (lf 15772000427) (lf 123157382692916) (lf 15772000427) (lf 15772000427)) (node (lf 114912724033677) (lf 107762541953072) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007157) (lf 9445624769733565399078) (lf 2007157) (lf 2007157))) (node (node (lf 14026924169) (lf 8264961083723387158552) (lf 14026924169) (lf 14026924169)) (node (lf 134702322573477) (lf 936833943771676680) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804653068487) (lf 1130537660848177232) (lf 135804653068487) (lf 135804653068487)) (lf 2089087)) (node (node (lf 118209782145171) (lf 8264961087021922041886) (lf 118209782145171) (lf 118209782145171)) (node (lf 516147) (lf 1130517865209397262) (lf 516147) (lf 516147)) (node (lf 876645) (lf 8560262102494514708488) (lf 876645) (lf 876645)) (lf 3309861)) (node (node (lf 1351843) (lf 7822230229749414133804) (lf 1351843) (lf 1351843)) (node (lf 140750441922744) (lf 16845832248) (lf 140750441922744) (lf 140750441922744)) (node (lf 1908841) (lf 8560226081394077073430) (lf 1908841) (lf 1908841)) (lf 3228009)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 139649520484396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276495052932) (lf 747687708499165220) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429720636300764741676) (lf 15972810800) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11342520453) (lf 12215148598) (lf 11342520453) (lf 11342520453)) (node (lf 1062952877763625100) (lf 8265105220901695832128) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206733) (lf 1130522266074546232) (lf 15101206733) (lf 15101206733)) (node (lf 17114783987) (lf 8560181064089500958776) (lf 17114783987) (lf 17114783987))) (node (node (lf 46731190542357) (lf 9371657643955939688476) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633159703) (lf 16845471756) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691760790363645214744) (lf 1130537662861443182) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 2105537)) (node (node (lf 48932092846089) (lf 819750800967778350) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575925) (lf 882790749048438804) (lf 4362575925) (lf 4362575925)) (node (lf 8929278100447367282850) (lf 118756785979406) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408183))) (node (node (node (lf 4630618117) (lf 10940022812) (lf 4630618117) (lf 4630618117)) (node (lf 127004935774343) (lf 11677532206) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729796874311) (lf 1071946881670430756) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114718439) (lf 114362497499206) (lf 17114718439) (lf 17114718439))) (node (node (lf 11610988683) (lf 15033720928) (lf 11610988683) (lf 11610988683)) (node (lf 1071952929991475342) (lf 117661971955796) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311307530389) (lf 1071964473856475204) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577896681) (lf 9445795923012080205892) (lf 16577896681) (lf 16577896681))) (node (node (lf 99516339626117) (lf 8264952078723155656732) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 1044920335097200652) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 118756383326216) (lf 1728667) (lf 1728667)) (lf 3211529)) (node (node (lf 972878684850667668) (lf 100066833006646) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8523358271) (lf 738675561106538518) (lf 8523358271) (lf 8523358271)) (node (lf 15906676933) (lf 135249863294996) (lf 15906676933) (lf 15906676933)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 13087604808) (lf 1006706695) (lf 1006706695)) (node (lf 128104447385737) (lf 918833285130944564) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 1044926383417786406) (lf 13758980235) (lf 13758980235)) (node (lf 140753462198504) (lf 135255768875116) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 3154370575) (lf 918826693161484312) (lf 3154370575) (lf 3154370575)) (node (lf 8929043885775664726162) (lf 738675560167014408) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426780905495) (lf 1130537660177088582) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248886969) (lf 9445831958406169002064) (lf 17248886969) (lf 17248886969))) (node (node (lf 84023517546404981246148614) (lf 139648446742556) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639145) (lf 738675560569667598) (lf 12416639145) (lf 12416639145)) (node (lf 1144037465621446814) (lf 7674728314962298044424) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3424537)) (node (node (lf 157234323775510) (lf 14362673238) (lf 157234323775510) (lf 157234323775510)) (node (lf 17114325151) (lf 1071941933532561430) (lf 17114325151) (lf 17114325151)) (node (lf 6912794663) (lf 127553416003606) (lf 6912794663) (lf 6912794663)) (lf 3211609))) (node (node (node (lf 13355835527) (lf 13087637548) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 963870381587365942) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 114359611818032) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13724904574675183108148) (lf 891813885987192880) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 114358739894408) (lf 7822284261949826400280) (lf 114358739894408) (lf 114358739894408)) (node (lf 134702591025317) (lf 1130531058946473992) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 1130531064315183192) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1720444884563640382)) (node (node (lf 118209782145159) (lf 10603790366) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548467) (lf 1130531059349127182) (lf 1548467) (lf 1548467)) (node (lf 942183) (lf 9445804897225986129928) (lf 942183) (lf 942183)) (lf 3227943)) (node (node (lf 1351717) (lf 819749695013699628) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 16845946950) (lf 581699) (lf 581699)) (node (lf 1621353597059760200) (lf 101166076067876) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3195245)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 7527091332868290822190) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 828752501791981604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726061) (lf 114361557975096) (lf 15906726061) (lf 15906726061))) (node (node (lf 1006739467) (lf 13087801408) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060943) (lf 954875276826345544) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430150867) (lf 1130537659237564472) (lf 14430150867) (lf 14430150867)) (node (lf 17114783959) (lf 7674737355146901635140) (lf 17114783959) (lf 17114783959))) (node (node (lf 86321931657363) (lf 11275567132) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104703966975552176150) (lf 1130494775330652172) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272279) (lf 9445363544462503018504) (lf 15101272279) (lf 15101272279)) (lf 3187075)) (node (node (lf 10330573028832560971784) (lf 954858789789138990) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094074909) (lf 936833944576983060) (lf 4094074909) (lf 4094074909)) (node (lf 7047258181) (lf 9445615749340171108366) (lf 7047258181) (lf 7047258181)) (lf 3178809))) (node (node (node (lf 9463472261) (lf 819744752982736926) (lf 9463472261) (lf 9463472261)) (node (lf 6715398561535624495238) (lf 9371900848231422787630) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259986953) (lf 1153011674963247140) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773452463) (lf 135253218738246) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10537246853) (lf 756690509505986584) (lf 10537246853) (lf 10537246853)) (node (lf 35737416622125) (lf 139652339056726) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307415701) (lf 1130538759554515012) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249001689) (lf 9445669823322025230406) (lf 17249001689) (lf 17249001689))) (node (node (lf 6641530511650192507012) (lf 100066027552796) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542169) (lf 1071941932861472780) (lf 35737953542169) (lf 35737953542169)) (node (lf 794709) (lf 140746616209416) (lf 794709) (lf 794709)) (lf 3326217)) (node (node (lf 1286299) (lf 963875884648546368) (lf 1286299) (lf 1286299)) (node (lf 4228243487) (lf 85222217875478) (lf 4228243487) (lf 4228243487)) (node (lf 15369543845) (lf 7305739396888977145876) (lf 15369543845) (lf 15369543845)) (lf 3293509))) (node (node (node (lf 1543626759) (lf 783720896249823267) (lf 1543626759) (lf 1543626759)) (node (lf 1044928033423917192) (lf 1144013269854912564) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388872717) (lf 1071947981182058534) (lf 44535388872717) (lf 44535388872717)) (node (lf 140753327947984) (lf 135256305746036) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 10671480967) (lf 6641602569237720039448) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864341) (lf 85221278351368) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748167) (lf 1130522267685158992) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153056760913526968) (lf 9445831973799331790956) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 87421443301511) (lf 774706002158518302) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973658265) (lf 85221681004558) (lf 101716973658265) (lf 101716973658265)) (node (lf 1585337444088873040) (lf 9445615746041636225032) (lf 1585337444088873040) (lf 1585337444088873040)) (lf 3440927)) (node (node (lf 122606218043535) (lf 6641611587432091074604) (lf 122606218043535) (lf 122606218043535)) (node (lf 96718788228421268288241712) (lf 1130538756467507222) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638257831) (lf 135249997512726) (lf 15638257831) (lf 15638257831)) (lf 3490145))) (node (node (node (lf 7305658333200028598407) (lf 95668450951214) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416781) (lf 116560447045686) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449747527) (lf 138004279394352) (lf 7449747527) (lf 7449747527)) (node (lf 134706483601589) (lf 936857579513495600) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1204243) (lf 10201137176) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 1130534357481406472) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 1130537661385048152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445881521099197104318)) (node (node (lf 7896026202252887867526) (lf 8265105202209998159902) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564851) (lf 1130534357884059662) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 9395634188) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375405)) (node (node (lf 10773348927598900822020) (lf 918828887084433452) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728707) (lf 16846094424) (lf 1728707) (lf 1728707)) (node (lf 15638257833) (lf 130852890460196) (lf 15638257833) (lf 15638257833)) (lf 3342701))))) (node (node (node (node (node (lf 286739) (lf 3277173) (lf 286739) (lf 286739)) (node (lf 99517145063557) (lf 112161729380396) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115941660810297348) (lf 15973179502) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908905) (lf 135251071254566) (lf 1908905) (lf 1908905))) (node (node (lf 9740205143286557491204) (lf 918841538044854318) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304812884133) (lf 954868679756546112) (lf 130304812884133) (lf 130304812884133)) (node (lf 183623811121166) (lf 138005084799024) (lf 183623811121166) (lf 183623811121166)) (node (lf 1103514964915290292) (lf 1153040260453302320) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12013723795) (lf 123155503644696) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 698136016963354636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 1130534363923857512) (lf 53332287348809) (lf 53332287348809)) (lf 2105599)) (node (node (lf 31337759301653) (lf 810742502201393196) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466523) (lf 738675560972320788) (lf 1466523) (lf 1466523)) (node (lf 1876131) (lf 7969930265536739541004) (lf 1876131) (lf 1876131)) (lf 3178801))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 9371765740242601426990) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035945575395639430) (lf 1130512369127571492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1067481769849749676) (lf 140749837434936) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7453250302387237781643) (lf 13691543628) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 1144031961552699464) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929188018558074372242) (lf 1130517868833275972) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310421719) (lf 8560226106682844512324) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117110136283283) (lf 7527055294175667142684) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968320663) (lf 1130511268005314572) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905638552) (lf 7674521149379438624776) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3293443)) (node (node (lf 119307280507017) (lf 864790095776448564) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058205) (lf 1062934734143586324) (lf 12685058205) (lf 12685058205)) (node (lf 7852564549) (lf 91269397528596) (lf 7852564549) (lf 7852564549)) (lf 3522875))) (node (node (node (lf 11074117765) (lf 95668787241006) (lf 11074117765) (lf 11074117765)) (node (lf 92919941079177) (lf 7527091336166825705524) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166948361) (lf 1130511269750145062) (lf 48933166948361) (lf 48933166948361)) (node (lf 17248936169) (lf 140751448047696) (lf 17248936169) (lf 17248936169))) (node (node (lf 13758734477) (lf 85772107743256) (lf 13758734477) (lf 13758734477)) (node (lf 3691421747) (lf 1130481580922486792) (lf 3691421747) (lf 3691421747)) (node (lf 1098997070630109332) (lf 1130522267014070342) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17248985321) (lf 9445804931310846591046) (lf 17248985321) (lf 17248985321))) (node (node (lf 7822230220957885309060) (lf 10469572636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107974313) (lf 1130538755796418572) (lf 101717107974313) (lf 101717107974313)) (node (lf 630813) (lf 936823494652854280) (lf 630813) (lf 630813)) (lf 3195157)) (node (node (lf 86321998758028) (lf 117659019165768) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953575583) (lf 891797948437413910) (lf 12953575583) (lf 12953575583)) (node (lf 7047274567) (lf 9445705824631253565460) (lf 7047274567) (lf 7047274567)) (lf 3408207))) (node (node (node (lf 4765048839) (lf 810742495423397932) (lf 4765048839) (lf 4765048839)) (node (lf 3154485291) (lf 7896161325630509187124) (lf 3154485291) (lf 3154485291)) (node (lf 130305886871749) (lf 1130538757541249062) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577880275) (lf 9445705833427346587684) (lf 16577880275) (lf 16577880275))) (node (node (lf 783713206178758790) (lf 7084360455804573614104) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740197) (lf 1130511267736879112) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116164807) (lf 1071971070926241872) (lf 135804116164807) (lf 135804116164807)) (lf 2089211)) (node (node (lf 118209782161559) (lf 98966650126366) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416524441) (lf 891797947900542990) (lf 12416524441) (lf 12416524441)) (node (lf 140752589668560) (lf 8560226073697495678984) (lf 140752589668560) (lf 140752589668560)) (lf 3195173)) (node (node (lf 8191210140077751713934) (lf 6715425585324827770924) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231151800) (lf 1269808) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781927) (lf 8560172038198548529174) (lf 16577781927) (lf 16577781927)) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 9371900847131911159852) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276964839618) (lf 16846340214) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040943787) (lf 13288128560) (lf 16040943787) (lf 16040943787))) (node (node (lf 11342520455) (lf 1144009973803499566) (lf 11342520455) (lf 11342520455)) (node (lf 1062944631225090188) (lf 7896161332227578953792) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436448841) (lf 1130512370469748792) (lf 5436448841) (lf 5436448841)) (node (lf 69826975031351) (lf 9076680890955053170744) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15944596496403) (lf 6715326497336932417564) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424767508519) (lf 698140415009931276) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287332377) (lf 1130534364192292972) (lf 53332287332377) (lf 53332287332377)) (lf 17249067201)) (node (node (lf 31337759285257) (lf 963864889532268588) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056347) (lf 137998641790996) (lf 2056347) (lf 2056347)) (node (lf 1892515) (lf 90169483231246) (lf 1892515) (lf 1892515)) (lf 3391797))) (node (node (node (lf 4630585349) (lf 13087473688) (lf 4630585349) (lf 4630585349)) (node (lf 127005338443943) (lf 918829986596061230) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259987013) (lf 1130531060825522212) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523735087) (lf 127556503011396) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887652997285959254020) (lf 14228414548) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403384938639) (lf 117661435084876) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433477) (lf 1130531062973005892) (lf 7852433477) (lf 7852433477)) (node (lf 140204310192311) (lf 9445705851019532632132) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99516071190661) (lf 7527082315773431414812) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076626847213796245654) (lf 1130517865075179532) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826971) (lf 107761266884616) (lf 1826971) (lf 1826971)) (lf 3547567)) (node (node (lf 119309428007049) (lf 1008905283852566580) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592311) (lf 1130537656821645332) (lf 4362592311) (lf 4362592311)) (node (lf 15638241477) (lf 108861583835156) (lf 15638241477) (lf 15638241477)) (lf 3440961))) (node (node (node (lf 13221798021) (lf 100066833752118) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402121) (lf 7822284277342989189172) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 1130517866820010022) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709713) (lf 130857453863016) (lf 15906709713) (lf 15906709713))) (node (node (lf 112711552966797) (lf 819747501359153176) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 1130485978969063432) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 1130533262130511942) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443580601) (lf 9445705857616602398800) (lf 16443580601) (lf 16443580601))) (node (node (lf 47832447000599) (lf 116558702215196) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288719513) (lf 1130485979371716622) (lf 106115288719513) (lf 106115288719513)) (node (lf 17114587351) (lf 7674674271766769500168) (lf 17114587351) (lf 17114587351)) (lf 3326231)) (node (node (lf 1302559) (lf 963886879764824148) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 1130522263792844822) (lf 17114325175) (lf 17114325175)) (node (lf 7449927719) (lf 108861718052886) (lf 7449927719) (lf 7449927719)) (lf 3424599))) (node (node (node (lf 13355786375) (lf 918828892922937388) (lf 13355786375) (lf 13355786375)) (node (lf 11745452171) (lf 139650057355316) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 138001863180336) (lf 130306155323533) (lf 130306155323533)) (node (lf 64329148440629) (lf 9445669805729839185958) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14026907785) (lf 100065759117336) (lf 14026907785) (lf 14026907785)) (node (lf 103916265447589) (lf 1130517864806744072) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 1130538760359821392) (lf 122609976533143) (lf 122609976533143)) (lf 70927023792239)) (node (node (lf 100615985488007) (lf 100066161770526) (lf 100615985488007) (lf 100615985488007)) (node (lf 417835) (lf 972862741193359374) (lf 417835) (lf 417835)) (node (lf 942181) (lf 9445705818034183798792) (lf 942181) (lf 942181)) (lf 3326245)) (node (node (lf 1368227) (lf 7896017206044386557996) (lf 1368227) (lf 1368227)) (node (lf 140750441906360) (lf 13154607172) (lf 140750441906360) (lf 140750441906360)) (node (lf 1621353597059760200) (lf 9445669796933746163734) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3260777)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855906) (lf 7084360467899201519662) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670172895966150788) (lf 1130494776941264932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1639370194860736556) (lf 16509747248) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 92919001325701) (lf 107215269199936) (lf 92919001325701) (lf 92919001325701)) (node (lf 1433647) (lf 117660629778496) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 1130531062167699512) (lf 15101206733) (lf 15101206733)) (node (lf 16577880279) (lf 7969930289725995352120) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801155093) (lf 783718704608559132) (lf 46732801155093) (lf 46732801155093)) (node (lf 93694038668630720082395158) (lf 738675560435449868) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622509781) (lf 1108016360619688046) (lf 123709622509781) (lf 123709622509781)) (lf 17248821441)) (node (node (lf 10330428896601853558792) (lf 864786797241565230) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362575917) (lf 1130511268542185492) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 130851414065166) (lf 1876069) (lf 1876069)) (lf 3424567))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360903) (lf 7822338317239982850094) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 1130534359360454692) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911023) (lf 118760544075846) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758472331) (lf 15033983072) (lf 13758472331) (lf 13758472331)) (node (lf 1071961176664260750) (lf 123159530176596) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470319301) (lf 1130534361507938372) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896665) (lf 9445804930211334963268) (lf 16577896665) (lf 16577896665))) (node (node (lf 117108525670533) (lf 98966515908636) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558581) (lf 1130531059214909452) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 127552476479496) (lf 2056395) (lf 2056395)) (lf 3227913)) (node (node (lf 7969822186296669536392) (lf 963870387090407478) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228309039) (lf 1130493676490096662) (lf 4228309039) (lf 4228309039)) (node (lf 15906676901) (lf 140747421515796) (lf 15906676901) (lf 15906676901)) (lf 3178821))) (node (node (node (lf 1543577607) (lf 123156577935456) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160329) (lf 954862082686779444) (lf 128105521160329) (lf 128105521160329)) (node (lf 1053954476615417994) (lf 1130531060959739942) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130857723298000) (lf 140753327095916) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 9961448981879698046982) (lf 963862689435271192) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1482805) (lf 1130493675550572552) (lf 1482805) (lf 1482805)) (node (lf 1540279456911376406) (lf 1130538759688732742) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 17248755897) (lf 9445795934007196483672) (lf 17248755897) (lf 17248755897))) (node (node (lf 87421443301523) (lf 819747501761806366) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639129) (lf 1130493675953225742) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 7969876220142187741192) (lf 1843297) (lf 1843297)) (lf 3490073)) (node (node (lf 157234323775502) (lf 15033761888) (lf 157234323775502) (lf 157234323775502)) (node (lf 1581121) (lf 1130534358420930582) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 129752439291926) (lf 16040927463) (lf 16040927463)) (lf 3277145))) (node (node (node (lf 11208417415) (lf 819750800632234030) (lf 11208417415) (lf 11208417415)) (node (lf 26941055131685) (lf 12214403126) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027697804) (lf 138002668585008) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1675403389523623988) (lf 891820483057057840) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 13959807116) (lf 7896071238244798824472) (lf 13959807116) (lf 13959807116)) (node (lf 134702591025301) (lf 1062934733338279944) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 1130533263338471512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445881521099734106334)) (node (node (lf 6715326495144419672198) (lf 1144001175227007006) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548459) (lf 1062934733740933134) (lf 1548459) (lf 1548459)) (node (lf 843843) (lf 9445831918823750402056) (lf 843843) (lf 843843)) (lf 3260711)) (node (node (lf 10773132750418740527108) (lf 7822239236948668891180) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1614019) (lf 13959913552) (lf 1614019) (lf 1614019)) (node (lf 197919140266056) (lf 108862657576996) (lf 197919140266056) (lf 197919140266056)) (lf 3244397)))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 7822239238048180518958) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 1130504672546062372) (lf 127008023044231) (lf 127008023044231)) (node (lf 130307900154029) (lf 118759604551736) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9597722763) (lf 112161125400648) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 13690830920) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309199059) (lf 1130538758749208632) (lf 16309199059) (lf 16309199059)) (node (lf 17114783927) (lf 7969885260326791331908) (lf 17114783927) (lf 17114783927))) (node (node (lf 99516071190675) (lf 6641602571436743295004) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407757334) (lf 85221546786828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384921) (lf 9445372551661757775880) (lf 14564384921) (lf 14564384921)) (lf 3195139)) (node (node (lf 84122774184073) (lf 963865989043896366) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 1130517865612050452) (lf 12953559221) (lf 12953559221)) (node (lf 7047258149) (lf 7969930266636251168782) (lf 7047258149) (lf 7047258149)) (lf 3211577))) (node (node (node (lf 10000343173) (lf 10940039198) (lf 10000343173) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 117659421818926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933703852101) (lf 91269867372582) (lf 48933703852101) (lf 48933703852101)) (node (lf 1144045712696983726) (lf 140750776959046) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11610988677) (lf 6641530511643681980440) (lf 11610988677) (lf 11610988677)) (node (lf 167129056133164) (lf 139653010145376) (lf 167129056133164) (lf 167129056133164)) (node (lf 134704738771093) (lf 1153029267149291588) (lf 134704738771093) (lf 134704738771093)) (node (lf 17249001657) (lf 8560262136579375169606) (lf 17249001657) (lf 17249001657))) (node (node (lf 7822122132367603810436) (lf 7822284264148849655836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1405154423445291032) (lf 1130534357749841932) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 794701) (lf 9445471630853560107016) (lf 794701) (lf 794701)) (lf 3195149)) (node (node (lf 1302683) (lf 1008911880922333248) (lf 1302683) (lf 1302683)) (node (lf 8523341871) (lf 137998776008726) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041038983332) (lf 7674674278363839266836) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342661))) (node (node (node (lf 2617368583) (lf 783720904101576748) (lf 2617368583) (lf 2617368583)) (node (lf 8560118005452542083208) (lf 7822338320538517733428) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928820162573) (lf 1130534359494672422) (lf 59928820162573) (lf 59928820162573)) (node (lf 1990771) (lf 140753863966836) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 7527046284777389129752) (lf 11745222791) (lf 11745222791)) (node (lf 64324987297813) (lf 137997836484616) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881991) (lf 1044949473161969744) (lf 122610110881991) (lf 122610110881991)) (lf 1153056760913395896)) (node (node (lf 100615985504407) (lf 94568603549726) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622761) (lf 137998239137806) (lf 12416622761) (lf 12416622761)) (node (lf 123710025179345) (lf 7674737322161552801800) (lf 123710025179345) (lf 123710025179345)) (lf 3473695)) (node (node (lf 855771350710796430) (lf 783720897994670124) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806492703664705601592) (lf 11007123492) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577847527) (lf 140747555733526) (lf 16577847527) (lf 16577847527)) (lf 3514795))) (node (node (node (lf 1122313) (lf 107214061240366) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 8265105215404137693238) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436399631) (lf 129752774836272) (lf 5436399631) (lf 5436399631)) (node (lf 16443547861) (lf 972886377069330480) (lf 16443547861) (lf 16443547861))) (node (node (lf 1543675923) (lf 112160387203096) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 1098963530357309448) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 1130538760896692312) (lf 1777753) (lf 1777753)) (lf 9408965512754617893054)) (node (node (lf 7896026205551489900678) (lf 117658348077086) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564843) (lf 1130538755930636302) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 129751768203276) (lf 1892581) (lf 1892581)) (lf 3359023)) (node (node (lf 88255274414894044026257412) (lf 963864884029227052) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 15570526312) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 135250937036836) (lf 15638257833) (lf 15638257833)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p30218 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe422e8c5d10f8a022e0f5808aa0a7182430a505185ee0502827c0ff02a941362ed8f54a097128429d458d8b1a163c012502387ea0c5480490310f8b408c3e2504987f216b4823c04908e2104a273c4e70a753dd61fc85d91ee9411634a8594a087016c2e850418f52204281fc8170fca15f2120c1ef048140f640a880a9f8f07ac02c808b8ba63f1a044c0890002022a81dc323048140e61f9802f080d40de0d08f68a0670fdc8194fb584e20e423dccfb50f7140d60178fa8a067013420a503183d617541134f7b8bba3dea7dfc1eb03160c347df8088a05f0a64112502d852e039a2e8c3f50ba2133c20e502b85ae0cfa814c7e90be5409e1ea8f958aa6078a3f9c7f30ef51ffe18682dd1f2a1ffa812c00b003616e425d8414a0471f643bc50218a5611ca80fc5990be940762ef86b12037164431f50199f421fa280bc29b04493ea61f985a70956101a27dc3f91f5113e627c852909f5405603d8f3ca027127427b50118cc616e42ca500f895a101a806c5b909763eaa77dc3f71df5402e18a87fe8fe71ea43f985f0a013174426a841ca00f3fa402d87f1010e1cee3ec873a884f069c035809a866317940378426865f0cbc1be83309f3307a47cc47ff83d61ffa802c00f001605da801c00b02f11ffe2e48063044d10861fc84208e9b07ac07f8187061a089c0aa87770ffe1d32800c07508490c26103813b060b0c241ba83049fff1bc47feceed03a9158e2a485628fa301ec3e84ffb82c2154427b4ff9825a131a7fbc4e108413fd65298ff3872a0e5c4f8417f93ae1c0c4ed417b82fe005c0bd4ff18d3e3dda7f7c1ed008e08527f6c10102793fae00e80bb1e0d3fa62e385f49fcf099c1534fe58b7a08727f1c4b90a7507961bc83730a9a0792121c3cd07a2090a7f0c3cb06513f7e08081789def3bdc1534fdd8f521fca0fdc1e9006609fc0fd476f8bea07a413f80330edd3f6e1b18fd98e2a0fb27ebc13906053c460df8f110a753f560928ee29fa707bc7e8c5e704853f3e1b183ec8f4f209c1b887b50f4d3f3618d88210f2f204c3cb41cb837a072a7e5c49f0cd5200e40b88029f9307c413580249f8f0c3c1134fc5803216527e1c3f500ce1072403c7ff100d3f060f785e30b293efe1138fbd8fc61cca7ddc24b0bc601b411f4fb989663eaa7dbc0850ecf1d9c7dac8170e69203e3f6878b901e1e2a7d9c5f3044a3ec63f187e88f0f20543c347c18f8220543994faf889e10d45754fad993a0b645d74fab87ee3ea602184149f4f165437486670a753e961d883dc880b0fcc2024fa38eca3e8640a87c09f3f07a40fd4f9d87e6167422084049f371d043b44f9985b2167c01b81fc9f2f167422285f49f2b0cfc3b888150f393e4e080813e9f23154c1ea86fc9dfb0f3477e46af8dce153c35786fa9f1f0ee40a581d49f1b0ef406a81d69f170f2437386950e161bea0f1c1bf03c53e261e486fc828f1364395875c82830504007814687df07b402085bb05ea094410d43ed87de0dcc1f64f87809a10427c2c7350e430024390871e9f07183422b442980f210a27c0c6e70d2a1bec294866a8eab204c3aa442987f213c42f284289eff0f4c37f4f7d8b5e103a7bdc1ef064209341204f798b3e07ea7aac3f91ea93dde1e786f89eeb13842134f73896e14ea7b8c5c30bed3dbe16883909edb1a0c3704f6b85920caa3ebcf5b0f3d1c9639287d70a293da6080817c8dff1b9c37f47a18ffe1e82211c3f908453d9e1fb81ed009e00927b2c49d0a753d3e7a785149ec73d7c2fa4747902e1d1a7b0cb7d16f614ea7afcf5b0fd53d762de804f08251ef63ec87bc9eb7205c3b34f59866e2332211c4e308453d5e2ed8f489eab138c2134f5382023d4602582fd02851dbe3f981fb0e531ca43b740a78386029a7a7c7ef1e9b1ffc3eb4f4b87f2108a7a4c3f908493d1e2f08f458bd20aca79ec3f91e790bb617685bb0cca1a1a7a1c629056d3d0624388018e5a1d7a3e4c8010f913cfe37382430bc6179c37f4f3d8bd2109279dc1ef04853ce608081769e6f0ea40e44f35826e04940124131824204c40124f3384d20ada798c3f908513cbe1fc85e908513cb60f785e904853cae1d183ea9e531c243858a988f771eec3a0c80f0e813c960de8f248e931ffc3a447f7901e1fda793c8170f711f462f482408e5b1cb43e447cf8fbe1f42395c72b0f9d1e6e3e887df0f353c961d181ca9e471ef43ec876c8df31b9c37c4f218bea3c7e3dc88170fd53c7613482b29e3704ec20684ca9e330ccc1c282ba9e2f07c40f983909e2b09a41484f03875e3c0a789c201074a0a2a788c10903c53c3e17287ad0f1f20643c74f0d87f2178403c84249e170b24784c269074a0e423e6c3a702563b8a398c7310f9a1362783c1cb038e0e9c0a14f05854e0dbc18d4f03858e0c6a780c35303713bfe09981ba9dfb06fc0af81e29df716e420a4ef98eca1f8e40a87708f67209c1ee872f8e5e1eca3c2c72f0f091c7638e87e30af93bde77b86f2900320044114ef790461e0640087808eff20743bf4ef582020092779c1bf03c93bc624e84c69ddf1eac3acc81d0eb13bb641287618fbe1d8240dc81d10350d661ac839f07c93bae1d2828c9dd30f84773c81b103a1eaa772c1bd019e0ea40e541c9837a04b40e44ee3837a0722770c3b303a90f8e19d83af07c53b7e308838b0a75) (ReplayFast.packedGroup 6 0xa644cc512380d6069404d512184aa01040369112a23f16c410c511d9eb61fac7f4511b807616ac88b82d922331efc39481fca22f12b4203478780be0a642e48786a22b3d8c3da51138bba16c4888c241047e086c7858218a21f16f410d510d87420f94885c37f05211f0e2de82188e4b420426887250f8544260208214a20f167c7b151059f32440e7ad87eb0be11d263a4876aa2030cd4197830d136d43fe1d38ee2a1fb167c2fa50978076101c0fe84a9212d3ec62e48fb0a107016484150fb8c4a195a87cc2af21ef178c79d471f82021c7c7ef5011855e404287ac3cd0659438e2ce90e2a103019484050f38bce08fa878c2d11f1143be1388594a1db042c01250eb8982105a874c3c707d51eee2d1809d006a09f405887bb0809439e2618142a1cb0ddc0e550e39e42427a82ac06320a943861e283e89f633ec483f45f98bf241fa86fcf2721bb1fac2fb50db87aa43662a98ef2a1af1fa47f450d58fe217da2fcc7e30bf13e5e79387eb1f2d434e093810aa13f00d484f4a758b4e101a4b9c96912e6052c53a4969829e05344b450d1829e1072867c8d3138e05344ac50cd849e026a865c043219316bc20950c78a56159a862c7e30441430e1d18ee2a1830b2c08550bf8a46105285ec1ef0bc6090401282cf021537de262853108e9363e6fb8d8ea177104c20885b9098d17e63f485f78bf215ac2fb50b98a9a078285bc0ff006202743904df7a16a37dc6fc4efb89823bea85ac06f1e951ede03787b6a167154c0f350b188aa029a857cc25184e14ea78cc3cb1e3142b61c283328e4f1c9c3bc4fb19f624292234c0a108d23e0a855d0a50b3a00e43f58f27080d42a63ac81d4a0ff017c83f50a78b920892852c59d0be5428e2f08f30a1431fa42f8509f88ba3e726fbc47f1bed42762da8412a12702cc0125077879a418e2a68ef2a0471c5c1f650118bc608fa807c59d1fd140262cc85f080131d2400447b78bb63cc20c4c1890f6d401e0348f489f6710f48034f07837a3c1a7bcc5c91f653cfe2e485f68f8b019c3e24f0383de3cfa76fc6eb1dbd20761fb909c903301dc8494817887241da40ac05520fd204e02c902e8ae3018c2b847e787ee40423efc06720451f761fa90088fb3019c83147b583d23de20fcc1e903f107fe0f481fe83ef07a40fb41fd83d207f2201c3f3080510261f984088f530cdc781422983d608a2110c1eb044110761fa841c844b07ac112422383d6088a3d2c445201d1d8e3da87628f271f7c3ee47578fbe1d5a39ec7a90e791c9e3ec87268e871f643a1479190261e421b8c81906e11cfe40e87928e47205c39f471b902a1c6a2bec7e70af90dc63d2837080131c8c004471b8e360022393c7270011410e2f084208ac7145c2b1503180ce40c2800c43b20853f961fc9000848707bc1214fcb83da3f927ddc1ef1f753e263748fca83f716940fd4f8387f63e0a7c3c3f71f0d3df63738f88884701e42114f5587ee3df237ec0791ea9042e0e0810a8cd71ba4335427383e209ca37bc6e70ded1bee37386fa8c231b9c37e423f83de08fa22bc3fb08ad071e0de81c6839b06f40e6421d83da087210dc1ed0435085e0f68216843307b410c423d83de08f2208c3f70821105e1fb8416894f1bac30842d583e60b521fec3fd094d08560f6821483c306fc0f041e7837e079a0efc1bf03bd104e1fb8412881f0fdc2074f7b80ee3dea357c3cf0d5d3e463738f909e5b01ec7964f5d87ee3d7284ec46d082541061c2837f0655202e0ab80248e3f03640124295888a4102113c5c903d64234113428f851e0ddc14a457b8fd61fa440b88150e3e202c004857b0d25403e01c900ea13701bc84cc5e11e910cc61fc84e10661411e2da90469e170f2c78550938202424a84bc2d702854256036824b20751dee3d4877aa1270c9c0be509188aa11da3a7c66109aa0c543a74fb383d60a6c7d9508f8086109a2f7c59b0bdd3dfe2a78f7ea08300e47cb8f1f201d1d3e0aa869320821d3a846cfb10be940ee0f7903a9fef17947fb508b85ae046a807c3f30b3a403a840c3f52101422603c8f2ea10f01ec7974105820a14ea203c3f3080d42160f58226a0ab07ac2e490549fa301dc0f783271fa11f460f787d0a10700ac0c88086a103134420e501783d6405a3e8c3210fa141fe2e4902ea0fb028429d507b80ea3cc283cc59d0b8617ca83bc59b1fd140ee2f3903aa0eb3c7c7f44fdd8e7a3f742f950739fba1cf2835c7b9010d06a60d4906aa09b3ef404044e789da139a408c77b0afa1ea43f3480d80f2413225ac4b50a751d36031874c8fcb176c212c3f900de10921a0c3d90681001e2e586090d26203440888170f521f943a7857d000e05523fac8170fe941c602185af1f56148c04d4745902a1d12829c27d0b461184829506f8ee20afa836c01d01cd1e1e0f58786835706ac835c03f013541a62d7903290131dec33a87a91011419e386854b0acd40ce25e90328f4720743d183708c0b18142ca506587921c3c1f5502f83d640ba3e2c4d107ea17543e29063861a40c2830c1ef0fa1417e352832ea0bb067c04d45d180ce174282dc0db004910561fb84148f8b1f1420e5059870a0ac23c3c22505821dc63c38770a0af0ddc15847b7807212b407f840702aa1edc3a5c8150e9515c62b8856b20ab0c34113504787ee411a178c2f105d2)) (q (ReplayFast.packedGroup 6 0x2e9c68887351e4e29d2935c5390382070c0f7802507ee0fe42c2847924d62ce46588ccd006a49d46188219048e092457b8d01089249e602d85c724ef16748b4527587ee32c413c887108ba338c93892738c923402936c3f7196216ac13c803507f23334422824f15ee10c4936527187f233341fb8cb1085e21b2935c53907ee11e41fc926704f61694438926b164a2ca401d9271166a171c2179114a4e314e41fb847904f621c49358b2508b61924596526b87ee00cc230845f194a49ac937c649195949b602d91a2a4d709ec1fc83f7194216942e39269a2061ed2933c58507f20fdc933827d10e211846108ca10432091c1248ae5195a10f44365267838206f45928b29162e168c10c8245048e09245918ac1166a00bc224805b0b8e17cc3f587f11e4e1cec20380870952060c0c7813f1615499659e8b390b320de41c58291163e07041c081c316360acc14d886304f62c5c0f68f67004a2c941fc8b2900ce10bc7bc48638382070c431885f0049498e13d8b16a4c3070c0e08f67164a170c0f78217004a0fe42c28b29043210bc12385f315821fc4017805b0e76021210bc1c303823d9c592804100962b045858449215617cc25887f116821cec2dd8089031e2c8c1228216a31317a403d9188842f0bd410b525f84560d4c130525d82660d740db525b8c3618842ca52598b6a16cc2615257875e0c5c1ef92558f2e1eba929c1f103de0ac2928c16b02e20092927c2fd2475493613782b6a4970f342a8817303c549261e6815f03bd491e2a8816103c149162a8816103c53bde1df862f1ded48d61e6816f03bd3aee28d92349acf3a9c6b384311d75353621584431a99490e11582b4a48314ac23b8475009a480a91fc51d240148f604c80faa47716ec10e523987a60ae634e854f0df50ad615c837f056948de09681c6a44b0e9c912470d8e1a48c631c9230a46b04b4262523384564104159523187a61842917c0c5038d48b6252810aa45701cc11e522987821bca913c4970ad1489609581cc8f0b16dc10c42a7854e1e142445223864201dc79c4f4381a63d0a3c1c783054d0fa61ad83e8a44316dc10b50678d3e1bea3c1c7610f053c9624a906686df08ac15942e3818a3c9213bc36f04ee0b8a90fc5bb0dc1487638386391fe1486e04c83672433181c13152178a92159a90ac7090a96126c2b352138c4618742ca5211876a1bc2907c5212401473e38a91ce8f9f1f3c26c40b5817e02d2906c525240102d605a8024a417080412c520985920c0a903c52b08ed481624d80faa40716d420a52018e26479a8ffc0c701f547f609984c6a3f71e5c3ae51f98b72104a8fbc63907a60acc03982b6a37b0ea48de51f58942042a8f9c23701be0ac28e9c3a123a547c61008300a3df0e848e651ed893a13d28f5c0c3039947a638a91e4a3cf126c2b451e586ca0fb28e1c2512385478e31280c70521478606a81d89003200424451df87860d441f247a78d1e0b1c3d351dd87860d441f451c787a2471a8edceed03ad47662f2842089b71e6c26d51d78c5e1bca3e4c6f30f9212228eac3850519474e1e4871107d5474609c8ee2a39f0d6c1f645658a9214742b247a78f4e1bd28e6c3c507d5472e34786f0a39314842b251c781c2418a8e2c0e1056d1e163c287caa387010404d47cf8f9e20928e0c5e5084946fe22b853aa37b030c0e551bb809a42728dcc35107d946de0a48689065946d611582b0a36701e47a547c180b210ec2ea80870f8210728d8c5ab22753f7e0cf8fdea35f16c40208218a35b1edc0b3809a8faf453416d87d6a357015404051a9807645347918fa89deb01c477a51a782023d9a8d2c5d50449468e7db913aa3431cec044519f80e643e27a8c4bf1ea141b6038906d030146760168fb72305466e2e490fca333021439d87f11fd1465e1ec83ed1375465603a9098a0d741ac7d450bf8b62013c85f4a75896229d28c9cf27202300bc8b2477d8b7a2072150c07320210a7e2e485f48503167c01685c900aa1cd43998f5b0fc61ed40fe8815214e4214163839b053e0a843d1877d0501445e0158447222d46460238218a31f113c2fb41f785b207da8b5c5bd22d546362d482df0102462e3b381fca2b7012c8ad50978b56425a1a1c3d9068546262de804f2221461e0248410a30b13bc79851838b3e44ea8c0c5bd009e105a8bfd0d5011145f686a8084a2f7171c21e802d22f3167c8b4517784e60e428bac60f04e5435639d90d49ec7167c2e18f6322753f767ee9173805245c602a8084a2df09143e8516d89c63cba8b5c04f082945a67ee808489bb137c26e853a8e931d240fe51678e761fc47b851658b3a457a8b1c5af1039458602791129df7013477d481d809220728afc40722bb150c20251138492444a80bc5cf202d456e12985b122b30bcc10d515780f63d5a8a6c2db2299455603c8f56a2a711648a8c5ab0809453e2ed8fe4a29b16a40fe514b88a6129a8a4c2c906591f5e3eb833e8e931d2408d5147810a3ef4112514580ee444a8a1c5e9047d4506036809aa27f10d42f9513d88ba2712790cf21080944ee01982791f3d44e601c82d903f944de0208255084d44d6031830d210944ce27190b4a2633d7c2fb511d807610bc88e81fca25f0b241e5832c901f0afc40785f6a25b15fc7a4512b874a3c52894c15b0215449e84c8656a24b) (ReplayFast.packedGroup 6 0x2e1c4f0808100b621d24f0c1c1037e060c0c78185183a2ed42e5c32102ed085e10b85cb17bd21d67f290ae90cf17042f485dd184a30b402d8599087a45a2316d0730109172e2e58217180e498c0fd87690f16222c0e181bf01ce2d422e5c87506f20e2c1488359042e301c931852f0a7214d476f8027162e2b042d28f9f0eca1f8c4f085cb1636181602c90168b97182458b85a5004e3e7c7ad87eb0eda1cec3b2874b03d200440098a09166a17741268f3b164618b459283f30b961c7432f86048b97172c2e68b4516523dd48a78b31160e06548d5462d96462c5c0f4801100260de41c3804d0b5e2c2c17f859505b2197c43389dd0e3a172c3168b450d5227ca504c5c30be6112421e8451164a2ca4598804d22da3cbc7968b0b161e13341858057030a413a4f0c37907160a440e181bf24d6261243acb130a720d64021847906f20e2c1488217180e182493188750b4a07ec3b487f70f16414c30a9275111603b45b1488b853a0afa43ac043184220e623080951319085e6038539038607047b3847906b2012c020802706f20e2c148887511162c945608b0b0b4620e458d823f0b82177410b8b349117070c0df827d111611844f08a0901ce31fa504c9e10a5e0e0411f85e70dfe18bc504488b84fa2b944458c45047e17a42ee8ca1195a10f44c5488b8536261243ac04b0082070c0e08f67004e081c43a827d11162b945ca8af7188a2ce614d85cf00b20afc3b8822495ef070c0e08f67048a09246448cad031e170c57b901f20e6022257bc381070e10f42288ca119523cb479785e90dfa1384196488b84fa06f423085a320a6278449089eb0ff60a6c3de8405081204645c58ac9049211245d24875809601040e181c11ece009c5928ac11616168c41c8b1b04922cd42e182169073070c0df829b0b9e016411287730ef23c9c39d91171662039c583848323562ca40c28423161d0d661bc838b052214e40e0838103860d6441c81ed03ea3d9c3e58d11004a11e41fc8875111609f49338b3d164a2ca458d926505660a6c59a8255158210c443f488b87f214e423c838b037a0e0459c8d0d1962333444582b318b20a6c44380ad1065222e2e68035048e092457b8d010862016c93b487598060de41c582910a72070c0e088391ece11e40f680251a2207d41ac838124ce0acc939483986b20de41c5829103820e040e188391116498c61882b303de21d40124c31a4c607040e1886324fa49cc6868c31053631640f7802524e249b4680527390c6070c0df80e70382070c63f81ef004a0fdc939527d90c6070c0df8b3d24d70a740738b06a4c749ac9318b38911720e41ac837907160a4429c81c10702070c23c83f7004a07bc159887118fe218c935888b167149ae13c827d186131fe63f829d0532317263fc5390a5e14d45ac829b1ec121c60e181bf01cd20e61ac837907160a4429c81c10702070c0df8c7f163e320c60c887104fe11e41fb802503de0acc61f88630546039c5ae435986f20e2c14885390382070c0df835918fe2c7c6888c1904fe21c423c83f7004a07bc2c78839187e3d240fd8c710eca175403387e3044a0a5c07380d516b921c660c827f0382070c438846118da0fdc01285870825344658f8c7f06f20e2c14885390382070c0f68f670f96009423c8c6d07f2118463888a1085e10c463d825515b92dde622829916c5222e58d8b07162e0a6413d88628f9707040e187ca86b32ddc1bc838b052249ac29c81c103860d6413d827d162e07b47b3802508f22c941fc8b29111649d45968ce388562282445c27d07f22ca40e181c104f62c5c7b38b251636222c03385d501da2b0401784311089222e58d838b07020ac45838299111521160e181bf01ce0a5c8a3483b9f7a02123e5c21903da1614012435986f20e2c148926b16ee338c29c84791a2221c493a848d01a618a40e08381038606fc436927d03da00942c2883b108a08741ac848910d21f2c1d9876303ad49f60e081c324fe009493e8844a4ff210c93ec64904b949ee1d983de90e307040e1886f10e2009293ad27508be116c5925275965a1184652486d8382070c076927b004a21c493a886ca4f721bc4359275891e2fda688c38b03820e040e181bf0562218c9398025107234444375273837e21c441d8d1181aa2d8c2308b0699c70de41c58291038607041fb80250b0e3d9c5bb926b0a720e04209847724e6210c6718b1b0c92097407692531a222c1a939c1c303823d9c5ef4d118532218a671c1c303820fdc01288430b0e104c22c81bf10723d9c1c085a503f61da47ad87f70fd6192412e80ed24a6218c06a861516e62e9e2b985f096ef0de41c5829124d614e40e081c3167231645d3802503da161c2c78c3119c632c47a48ccd082611dc5bb87731eb6460c9394ce398b207b46188b390b1e46c43b287e316ee3d246664b77838606fc2ea806716ed2e9e1bc838b052249ac62c8b39038606fc1fb83f91962333401a85d500ce2e9c61882790b563e7c6718764974f31641fc8ccd00ce17541fb8cb1006a16140e181bf043208745d38d0104aa2bdc21880850e66338e3f18b77a05e08948168b76974f31641fc8ccd07ee32c401a842f0b3a2e9c67187bd22bd338e2ea87790fe241fc89f8b7701da338a5d3c3f719620fe4666842f0bda3164033803515ee098417982f5010a))) (q (q (ReplayFast.packedGroup 6 0x2bfc5928b3d165200bc83c805b0c592bfe0e181c11ece2f6465a8cd10b8e2bfa5ecc1c303823d9c2e18bef15ff00a485287f10e7628ce042805b17e528be001864517ce06fc1c583810386126c24c8f490bd20acc0738c7f146614fc5174ae195d22bec23e8aec8fa3019c7bc45cb89c23cc217bcbe70382070c17b85cb15822b947b387d115a9172e5f385cb164a17dc01487eb0fe23d6c39d9183011202146108195031a016c02c8c89178632848b78c448b972f9c0e081bd03863d9c2e58b170b3e00b42fb87eb0fe23d6c39d81fd01120b5c0c1818d03222c3c585804d1fd9172e3e881c303823d9c86a8029038206fc0448085030606540c68059183a2ed42e58c148fa344c48c142f785ee2f9a191c05b08390bde86a832321ba437c017859d07fe1e942038fa909522fac044808503060bdc02c81bd18c241445c542f7810a016c044818d030607040e181ef0fa2091417b8b9900a2498a17bc1bd037e0bda3e8c1bd037e02240428183031a016c3e882f7a446050417b8bd88fa32e643e88b80864743745608ae115fe17042e285c916062b64191903b1e76091414b8ad504f2203a57fc0350b3a07040de85f5052a1fac5648f271eb6101c7d491b109522bfc56a82f70096051286ec59d038206f486e85f5052a1fac3f88f271eb61cec9308ac1159200d48d884071f522b542548aff00960bf40a250dda1ba17242e381c103863c9c7ad87a50bee1fc439d926115822ba456c8ac9236207bc56a804b24c70fe40125261832a02228ccc60b1f81413e0e081bf09c605e2802c5c50be93f76106828a9eeb16d476fc46b0825344622090e29a1b016c680c195010d16360e081c30b1932365ae848319051dbe3b78c709413162431348678c9e000a3c6cc7108fa31d23b7cc7508fe2d72288c2d906b30c3c4d242178ece0202001cbe70006300a087c057030a0202001c35906f20e2c148821700061e345048535008600fc262853908f2043c13e851108c228143b78ba1191a42645cc476f895a2fea288c535008600fc262827d10ce32a43b7927513fa2814288809311bd1dbe84c8ca124de16942e384390edd33ae04e80b0991b14e41ff842d08f227f2504c00315a11e361bc838b05220d6410b800315a2043c0218bef0a72010c23c803f04fa11843c684610a7211e484c89fd173210bc6868ba48f1b42644fe878d123f2fcc2178bfe8f1b010c020803f0d9a06f44908379070e14d418384c913d60464502410f804e14e45608043008200fc23c8b2524c62c5c0878b350f1a192493a86cd16162c9429a8b31098a12b4502478d96162c5c5928379070e14d45a0830709921e32087c5a30f6a3d6c3f59099165210bc7f440039626085c1ac802706f20e2c1488003123e016c087898d16e621c414b82af18aa175411288450ee610c47ad8cad03f6013c616498d80b6166421e9198821f016c1fa827d004e02744c68a09195a013c0268c2d174a07a40fd87650ed21db438d87410e7602bc0878080941310c43dd498d8b3210f42e38fdc923f009c84c827d1992247c39a87730f120afc14b898d009a2e644388b6720fe46ac6248185031e178c79d8bc7064232324c6c53908f23284230844913f9247e2cc8539038214bc29a81c31e4e3d6c0fd90af1ece32842308449080902ae6568c4500b21724422400384fa085c1ac802706f20e2c1488539037a0e1c4c681f503d2169489d87650eda1cec0018a0908ee34041fa805b234602042188437194a33ac0268307173a0b7c48f89eb0156043c38d4d018b4a44ec3b487f704fa01fc07a91951982117c30c4a098c92085a001c5a522761da43a0827d004e282405880032346192403f80f5232a1b34666cccd198211346624ccd886e10ec66d4a09804e3334026845f08b2169489d876d0e763d5425d8649173a336c0c88089235610ec5b591951981263610b827d06b20de41c582910382070c504898d1a023d9c686c53908f233345034d0184fa01fc1bc838b052214d412c86cf1a0211642308c210db201342638f549a03192429c8477140d1ee63dc8084931b09f410b837907160a4429c8d010c9211dc6fc845f1319340613e821706f20e2c14885390382070c7b38479131a333632492749413085c5048cb1838606fc57bc2af01cd282610b807f0c9203d23ddc4610f7520e63fd87bd08091e3625882df13d9085e1c58217052e0d641bc82910f1a009c41c8af71582010c0208b2524c62c5c2d18a0898633d6c3c44af784fa0afc3c487f51eb6414c0fd886790ce013c0218ad490cf2b940208c20907314e459e8afb04fa010c23c883919691e361c58381042e0acc15b829706b2009c3c6926310ce1694504cf9f13e71da43c582be8f1b0e2c1c0821705660adc1ac8379052214e40e081c31ece11e402581c303823d9c14b8027037e27cc57b8c31141209f415f87890f1a1fd439d905301022e540c18185031e2f0c6448c5986424012504cb2508622822618c1c303823d9c04287350e6e3c9c3c582bf04fa2c9458585a3222e29d45988b4124c21b3459a4af7852e2cf465a827d08c226341248d050892203a4f9c1c303823d9c02d8a0913e621d46684a0990ea2ca24f9c27d057e1e243fa9053194221d62f48fe490cf009c29c852f0a6a498c58b8c3510ce0afc3c4878d0fea1cec8298c21009a) (ReplayFast.packedGroup 6 0x2b965b9829918a9226660a829916a9217e5f389dd07020e2c158886d06f22bc414588990b1e217c13c8f49184922665fb838107160ac443680ab0382070c572889900492bee04a898495d307040e183f7008600924eec38107160ac44368bf701562f9c5948b1b160e0a6444c899b8b1a3d2244cc539008611d404a8999091e266a436c86d17ee11fc5a8486d90da0de41c58af105162fdc0558be7000614e444c88a113ba2ba423a8afb086a10ac6564afb95f6025489e8bee95f707040e18afb00492ba60e081c3008600945748afb90d609e45ef4ae986f20e1c21a8433240630b467984bb097a09e46848ba5060e0b7c43248a187160e04450489988322c6c58b8899166a190456648998baa019c0e181bf086a466c3f487e3205a0892436c37915e22fdc5f380030a5e0e041fb886d164a2c6c58b842b00ce175401d847d167a19043218b35214a1fac3f48f271eb61f8c7ce87b5044a0af424883eb0ace2262436cafb06f20e2c578828b0a720fdc23a801317ee02ac5f3886d15d22bfe13c8c2095f70e2c001853907ee11d45fb8be707020ac457d8aff18fe19045818c55188a171c21a90e29607175414c8b630856438c5b94aff910e117423f8b6295f711fc5834af197ee070c0e08f670a7211d40f680ab008200945728b13038607040f68041004a3d9c5f78ae988ba338a572c3f917e52b6632182bf058233c413a827907b237e4648804104a21f2a10bc21703ed2b5616d8986959b2ca423e8b3c953b11f454e4ac988fa32d2055c0ab01f52b16014808495832e840ca8b90953b190459e4a19810a3ef480b49dd8c82000a4a2c059209a405a48bcce7088632d2055c0ab10ce2ffa450c2b310e12246014802f164922167cd80b091030d2c181485d90ba10ec2188ca890bb32842238cc4815f012c92740ab800602bc32280aa85ef426417b8449087a251217bcae9085e2b92055c003015e182c0558be7071607041bc81c30e4216d47b3828b05ee2b0456a8aed04f200cc8c184350ed22ba43a09195158a33ac22c862685ef02ac057844f087a0bdc66047218e4211242278ca48e432bb42208ae4815f02bc07d457b821e2e72057c0ab17ce000c1c583790af60a2c4488451089210f40578b31162e2c94594802d0b6a11ac8dd840f15ee2c2c25d8b07168201548c68183030a4142057c88d180e2bdc42e80af18521c845b7485d98421c845b140af95ee0de41c385b51eea11ac026840f09760c1c0578b8716961c8613c91831862222a057c38b07022bdc15b80290bda06f4057827916aa027402a829d0f1202b450c872102262a723c4c8a1122d1c8605681111102221439040af80521e243918f5b23062d5404e8055053a02bc42e886113ba0444390478980521cd43c4810f11160afc5a6916d18fd223629c852f0a6a42bc4468cd0912315ec5f38ac115f62b54446c5c30b3e440c8c1457b815607040e18f67111a2b0457d8ae50b8610bc2228ae915e22bdc56281c3038207b41fc802500962b2404e8f6715ca00d42ce83f31fee108c7a58f4916062b3426685e900ba03fc56c85f1062a15ea446c1c303823d9c0f68be700060e2c297838108a2112421e8ca9164a32d4650802907f200940258b9515ee0adc5b1809d00aa0a743288611197e0fe47fb842319762f0c377810f01fe22444468f8495ef0e2c1c081c3037e039c7a28fe4953b1cd40404a5589062d8a517cb7b17562f5440a80ff030a31740aa830b1e75271602a805716de1bf45a64945a1323282450cf3d04b9172e8278bc285ef465407a40ab97ce2b4417b8003038606fc5178aff0052172c05588a10b8e016c5ec8df908fa11fc61a8b55108a039c1578c14914317b429c852f0a6a42bc8ce8f6300b2015402b8cd118922d9c5e382a121f20c8413140ab805217b429c81c1038606fc7b3847511423284652847d08fe32d45b18af70155228601488a124f23302450c1ed038206f40e1909f08ba438c3df88a1138a25142e3873d004a081c044804b14aa044c5cc45cb95a2000c5f382f7145e2bfc29c81c1037a14d40e183f90b96336c5da8c2903da3d9c0128ca908ea012c84f845d098a2e843df8945153a045439e8088976b46747b1805900aa33e46288cb116dd172e0018be705ee2b4457f903b17be28bc0018be715a20bdc57f90dd20760fe40e081c303da3d9c012804b0b9632d45ca8bb51ee116462c88626976b00a43f587f11e4e1cec044810f0306413c5da45cb87f200a42e587eb0fe23c9c39d90df213e02240878183209e2f2a2e5d079214a17042e285cb1a2d437686a90dca1bf07040e181ed1ece00940258b9d213e2e525dac1c103862ed45e58f67213e2f0a86ec029011245cc042818300b2015c8278bb919622d3281dc279230646743b4876d00aa015c3c5873b057e022414b8183209e21c45a64aff96622bfc81d8b17005a435404480850306015c828503b95fe0fe40e081c303da16dc7b38025164a009c0258b0b20760224087818320a3413c587503b8e6a1cec79387f114ea41e48528b41167a17142e4860b168a2c6c3318fc095ff07040e18b292076171c02d8f67164a00bc93b4a2f95a228bc001864517ce14e4297853515fe40ec82890af1ec63342828c02900b62f640429167186940ee58b8b2917b3016c8bd4aff800619140e081c31ece)) (q (ReplayFast.packedGroup 6 0x2c8e0de81c301a20a248238c2094672c8c39a8a3296473c9c591916517dd2c8e8238c02963f1164237847118ea3e746364883837a070c4414b1b84ea0342587c2891bf12866237847119491f7e0de81c316c61f7c5aa4883804e00bc0168c6d18321f7e238878d8512034235ccc030006002c0298b73169601cc5ea88830d722c6c6248c5d005211f40428c4d0e761fc47ba8b7a8d73000c5a5807317aa300c5b98883143201c402985c90f1a00a458f8b29161e1f7c59e87d11f7e166c59186b916811e362e4800300a6002c60180850e661cec3f187f1214e2cd414d878d1eea42946364b358006014c0428735001601fc60180fb1eea464c65a4a198006014c63d8b3518aa34140148a189107000c0058883176a2e946644bb5887a2ed25a2c43d22f91f7e59a8b0f16362d1421e87de97ab300c322807f01f52ed62278cc108922d24650488d8baa204a441c0030016220c446843d174b2e9421b8cde911b3324594844f198219144464ba5887a10c47ba8cac974332346384b918c8a300a5c3cc7b089231b25aec2a316b92dee62a8c5d20f231125bbc07501e92c4e014894481af2dac5e58b2d189a2c4c014809d0532035a589d17316252dce0018075169701fc0784b4988d63d72592cc4d05322daa58bc64518e920ce023883295db219c57648338b6e0a2410c47cb8f9620cc2418ce6960f03a40014aff801600f40014afb80d231d44198b5c8e9316a416f874895d31b6418140d781ae1cca3a2c29903160c348d58fbd04411c6e0e081c303de01ec01245778b5600ec0a8cfb71f3d035e0f587450fc6089411080d70aee054438d4ad9889e17248bc49f388fe2fca438c07510e1247e39092771949225e63a8ce7202e3132447cf8d110f3bbc1ef488398f610f4638487f889211446544869933203544ac486790661f2a431c07b2285217e3d683da9067120423f8cd08f9714e4297853516d63d8423e8b668f8b27cc8c14771853641bc80b46ef861a2652004c0090235163e21d87c4815b063426887c08007000c24c87ca815700ec2d58b172361000e3e5800306f20e2c05580ad00820a2c32288550b1e2f9c1c08b13180e1dc415b82b315ee093c48c86ee8ee301045ef827901da2d4414e8afa8ddf2ffc5898bdf1ec6301a056c0030f96193c58981c303821bbc01283f9000602ac3e588550b1e2f9c1bc83810ee2191432880ad0496091c1f3883315fe277413c8c2d183a30f421783d9112d20ce4368868906330d42418b54815b0e2c0de8381056603b463f883310c602b4443477183860704377802507f2000c05587cb10aa163c5f3838b06f209d4145824710621dc46508645196a03b452a48318c8a0fe46648d0501da120c5b9477187f20e2c1c08645056603b463f887f085e31245b38cd120fe1dc444546ef800602ac3e5885517ce0e2c1bc81bd0a5e0e040f681ef0516191432786510c220acc0768c7f10c621f4447883111062bfc0568b35167a2d2421784450dde2ca45988331168921562da80431dbd163e43387cb01562f9c1c5837910aa07b4145884315fe163c13c80ed03de2c6c1c09253160e0a64423458f8b1e07b47a48ad910a521561bc838b01562154020828b10ce217c5f38ae916262fbc13c91830ed21e2c4c5891f21322bdc603888b16a12ba60208bde90ab07040e1885500492b662178c2490ab0fe442f88551233247c5f7486797fe217e43387cb80061f2c48c885f0c82337a42fc0ab10be07bc5748919194a07040e18b2515b2010401283f9198210bc42a4ad992322cb45f3885f0f962c942f1823f052e02ac0018df923061da43c58ad8964b02ac42f81ef15d22464652859d165a2f9c0e081c3048e37e489d8f5b0fd6025401283f919822c0e217900e923302ac42f81ef15d22f9c0e081c316262464127824716060fe404a802496072c0c6568c2d1992117401a82790b563e7c2158b179e461012581c5390a5e14d45648b03213e438c3df85c70e52460c8574b03994230842e38acda20e460a564c4350882328248cc85f0f960a8407b47cb8156217c0f78ae917ce07040de8b030f96092c1238ac912322c5c59a8b3d164a2c8c01d859f088241e43f58f271eb6101c0fe8f9909520b5c585803f028924665f380ab10be07bc5748b030f96091c5648f3d12322ddc4ee49198a722f9c055885f03de2ba423a8b030f960de41c5824705162b2479e891895932cb46528ce719be37e48d885c30b3a440a3e5cbf70156217c0f781c103861f2c020802507f22bc23e5cbe70156217c58187cb03de2ba41c5837905163cf429c847512332b3448c845d13fa10ac2208cc892332b2465047cb84ea1f2c48c8b4a8f9701043e5491983de2ba457f891908822cd413c8c2c923307bc5748aff0382070c5bd89dd07f20094013803f123209e46168c350b86438a48cc1bd162e2cd459e8b0b0b56170c85590790fd63d6c0fe811912312dee20c8acd16ef09e423e8c3496972cb413c8df895ff2bfc5924b0387160e0442f85dd0156093c11f82b7200e2bc65fb8bf315cb11f4603486d98220f645f5485f90be228442f886d232a2fca4eec5390a5e14d45948279215d217e4368af117ee02ac5f3800313ba217c63f8641113200cc13c8ae523061da43b687410f7a2c0c84f8b76960716d4021841308b233ac5b380431335) (ReplayFast.packedGroup 6 0x225c21b8c488aef15dc21b8b99021e2f1a2bbc57b179514e66688431086e32d47ba8ce685ef2dcc054914f180602a432080d71806411c390891717ee110c2408b6281af300c054864f05ee2fcc06b8be7022202a460183f90e36412435c853911062fbc1fc871b0386070401281ed0aee06f401780850e6a1cdc793878b108a21c42b58297080a11640688275057d15de2bb8c448a730fe4088871b0a72016402a8b588a730fe4088871b17ce070c0e086b9004a07b406b80a91806412432085388aef06f40e18c150bf2172c2bb46b981ae02a4601904907f2044438d8be7037a070c029807900ea190463f853910660a2412980d108b21ae401780850e6a1ccc79387e3080a225c2b5822516b2120462e46b99786311465a8c890b9e3efa29cc6b90a72329444b802f10751ae60de81c3186a32d40168577010a09d439a80d11e4e454a29cc1bd038614e413a80d108b217e480b87790e760214240802f16c517e660a8c45005a1ee48a845398ee230542bb8c4481af04445f382f7000614e4029801b19821c6c03c807501ad14e6001807f16ee000c02982f717ce02a46018b290052021439987e30c82014c6689017189201cc43342f7822202a460182f7005214e42fc8a9d165917e617b802d17be300c08882f7005e06f40e18289166a034229cc02d005e06f40e18f7511223084237878c85ef016c0888c03037a070c35c82f70bf23dd423780eb01a209d414488310aee14e22fcc2f70d7210645f38111015217e43e58c030f1207bc0e081c300e600941fb8ae500b6021439a8f27194a37e42d5915e8f13092441945f980b6021439987e30bf11d2e00d8fc48d73016c04287330fc6000c5f380a900fe300c32087210d7203d2390cc030c9e02a235cc0730bf3301c80b8be28b97116458d453994aa32d2088cc030152044417b864f15e10bde054864118050a06140843108863302140cca1086e32920aac5ab227104460058f57015301fc601838b037a0e0435c80a9208e2e1c5ff843d089e1124390887f14323284140800b004e011402382f7172a308465a8af7056e167c5b18055053a1e2429c8081128a1cd43998c451eb61d2c2f48f2f1e5a07f437e84cd061604440aa8bc28a73060c0c285ca85030fe460181bd03861c6c0688c4501d609d414485c916c63084409802d1df21ed2054cbff0d7201fc60181bd038628cc1fc85f90152009c017802d00561c6c50c8b2301a21e9458740a98bf228cc35c8c030a7202a414089c518060fe438d80490c8a3292140c6b9146614e41fc82810e360124022804716790a0635c8a330bf214e40548c030382070c1408f670f4a37e46738c75189a167c4614281988a203c02c828101091e962da881c850331b463f891e8153300c50c80a9037a070c005805300f601d4068881505123dd46108085188a0a045b145398bf228cc35c8c03037a070c1ff87a50a72002c0298075102a11bc32280d104ea0a2404285771832226448f481598ea205462645398f4a17e46018539138b19146268059138a17245c88845102b2dac41d8814938b2c5c60145398f4a16741ff85f914660fe435c807f07160e041598539187e31d46418059138a011c12e8af716ba26624e2cc0308de07040de81c3004a03440f682750aee306229cc80f18fe14e402a8085123f1ccc39d87e30fe2429c5bd453996b214e4461c0591ef1203e03f80d30a7203ac2e18c4d00b2247a3efc07b21311e9635c8a3307f21c6c02380450b3a17e46018ac10f4a2e7483c864517551e9651983f90e361ae402280470b3a2b0403d85f900fe203c39a87331e4e3d6c3f1874b080e1e943ef8cb1172203e23efc07b07f21c6c023859d13c2011403f838b037a0e043ef82b710c63cb413183530642271460c81fd0232230a4e2c5e9138a01ec83c8a2f099a3cba3efc0d30fbd203e1fc871b008a011c2ce8ac10bd201ec042808900aa06444e28cb10fbf41e429cc5390a5e14d47b080eb19cd17e651986b90bf21f7c0058049008a011c4078b1f19622cf42ce85f71583002c0df87eb0fe23c9c7ad873b080e02140448057030627845c08c59209e2b024f0cad913c12cf60df8c21172a167c65a85c30be61fac3f88f5b0e763e64044810f1912060c62c8bc2963f123403f80f895b3045c0fe480f8d721f7c022800b0bf228cc40780850112016402b818317162ee4827819118a1203e35c87df008e011402480110bf228cc39d87f1101e2c7c02c8ad8963f1cec3f887351e4e0fe46018c4516f62e2c30585e114ea429463085c50b6631943318594901f308460a859d053d1f7e2fc8a3307f21ae460181c103861c6c407845908e22cf45a080850e6a1ccc79387e3163e3e746108c4503da205401280750fbd2d060e081c300a6016401281ed18292cf635c85f9101e28cc1fc871b167a300c23884590e6a1cec79387f11f3a466c622480f94660fe438d85f90d7206f40e180d104ea203c3da876d0e762cf6042888380b22f8a407cc03038606f4068828907f21c6c60c8c1500b2172404287330e761f8c3f88815214e429459e45f994660fe435c807f180606f40e18027005e00b401588830e362c8c23880d104ea0a2460a85f9101e2cf63ef829710e12c8e6108b950b6e20cc144821d05e60982519c6b9180628cc013802f005a2c8c59ac47117dd)))) (q (q (q (ReplayFast.packedGroup 6 0xad22b6c6190ada185a60ec2c91e160f2c3758af68c37186c8a54c198d0604cc1824c158d1218a437a4c1184020a3a603c68104120c12601c625051d172e7c886310b952ffe2a28ab697f7081c1824bf78092131258dcb1b104d2fce303865a97df1bc48db81d497cf181c32a41f383e62d8a5f1c26907a618e43908b590bce3c725efc6391f212f569148f4303ad2f2e375826d0721083e1d2820f0d020c02405c15d10152f1e20d8e3497871a041824bbd8e0e3fc25dcc15723e92ed6303820104b52eae28d849d1ff12e960e082cb1e112dee0728b7a974339bc6f7830d1d352e7603b823e9733154c77e4b95824604d40124b918f86132a5c5c3a71fad25861d883b312c12e1e781807321b1240e1c2837707162d52464c90302a623225c0c38506ee0c025bdc0e3004929fe08f802492db078c788817c91db23b453f814d12d92dde166866a96e700ac0c78fb296df0c04181804b04311d5e3ab87b096d70b3433d8f8096cf1a747bf4b63859600925aec6810db91e0e7c683bd0f052d661598b4d056d2d5678b90ef07212d46023911e969b01cc1204b4b859a0e425a0c26d0b292cf6107828e966b221c7c74b339dde0f6a598c01d02f92cb6036823c965308341474b258aa60f5437f4b238272073258fc26d22952c6e39783de962f0ea406782908c7718ec8a54b0f8c721952585c3a723a12c1e0a981d495ff033c0e64afb8266132a57bc59515e208e41954af18d321a8c2ca4aed859243d2572cadd0ca92b861d2820f04d20a3256ec6330c6e165256cc03723190c7e217831e8e8b01643a24ac98b92407a560c0591a012a7621d8d0c84ef0e6c13b4a758b56447252ac5c7227d28ce1249144946311047d84a2f801a3faa440c6831101089e2d482269433127475d410f8056043a4f9c451210507de01b81f693c3017c81747ff830e1ffa4eec3bb23951f2e29187ca938b00ec8a8499f80ce46924cdc4472069265e01c8a74923f17848c249198342488a3eec06b1fbd019603287dc851316dc14443878b720e1a38dc3f90e351f0e02787c2922f09548d748c3809e3f2a450c3c7248918f61e9863d045e3c7244ccee30396027c79a4881859204e444046f187821bc244bc149215122461158fe091071a64351925a90ff152c1e786fa90fb12542b0487b8eb2206c0ea83110de121e6061922490e308bc31b8f1c90db1c3c7be4869818a48da2c6c6070b19219e0a58ee090bb1a7c196484b8c7221163838f9090772ccc598853a828f051c0ea4009813a00c40044833829a0752418c5090ab920561e591b4901f154c1ea86fa8f9714a43d2c68323f91e360af83cd06511e261d2835f040247548f8476f86fe0dcc31282908e430f4c31c86f88d731bec37b83ad0c5220040eb45f98d3641122e5c3d50aa63e4437d86352089163606183a904020d7c7898263070a023c04a82ff02463f222bdc20104c515de1ea90b28a7318bc5184289808e0a2410e446788ce14ea1b6c5b323310c7e017859d1f66171c2ce8fe9005e1fac3f48f271f42101c2828322863b0c7c1b6831c83a73d040e942438486078a29ac059214d14be7938f5b212d0e1e02690ea870301b4127907085ef01ac080819f02f9089e16f81fc81af423411240a9861a089a001c0a915a2000c0348b068007035c6018387000601bc29c8c0301ae0e1c001806f05ee33145b78ca910aa11fc66d42f79806035c1c3800300da023c035806f05ee21542bb42f78a5e14d406b84f507020e2c158857b19820bdc5e584d1133d15ee601843308962d9c664864109023342001caff0006163407790471e9215ec6628cc1087e32822bdc57b195210cc652457b885a10ac66d457797de14e65fd842d17e50e1e57f80d70382070c1c3800301de2d445fb8539004a0fe44f9453997ce2d441c081ef24a621f414c8be2870f0e2c29783810a6a06fc037806d00d6023c04682b109ea26648678bbd17720a645a642818b5600ec29c40d78502035c0378aff1335035e0548ad101ae0e1c5f98bf708fe2c1c5a8438781ae2bfc2bb8c0307160de41c08387037e01b403482b10af617e46248cc116ce41fc14c87750b961e2c56482bf0b6a40347d5904704ea277425e8219043a094418145f980d22d442bb80d70af60e04036838b00d20ac40358053037e172c1fa8c03085e10d46528c4d179616d47d5904703d641fc25e8b2d0ee642dc5ce45cb811e21a22bdc0690edd035e06b8c0307160e0442a80ef000601b403482b10b9615ec5f345cb80d22d422bdc06d12322f8c04791248aef035c5ff453994ea0b7c88c42f7964a31d2140c0a915a1044601d85ab1f3d035e2fd8c030c82193432780a901ae04444508ba111420e2c1c082b3000607041bc81c315c231fc01e83eb0502095c436887910f60092140c1c10386211c425802482232b84001838b070203a412782b7047d035e60186410c9e193405480d700da01cc57640d781ae2bec56e40d787160e041598ae100d231fc1bc8381011e0fac36c886d132d02a660183870a6a02a408880d705ee15dc29c81ef0bba193c14083f7213a480c92d84bb0d8219aa29ccc0301521904601811101ae0bdc29c857790ba3dd466645399806044406b82f70a722f9c054807f0e420a0482390690006014c07a80710af61de439d8577005200ac585457ba02e) (ReplayFast.packedGroup 6 0x46361da83b1075e289a8a8c3f903de45428c2cefb05fd20de2a08836972304cc3418b91183114068c28aa50a022a8a8c2c5070a1a2ad28bdc51f1e6130661b08c18a2f3005400580d09157141c28688aaa253047c8945175876620ca1c3c38717013fde2f485949adb01242094d61859a3fda6abce9f1aae35846b651738a62131a8b6c1a31f253afe29f89cc9d5b15044a34b23874e2c8a250c44f1ec50b2e25082ca8cfb0b3433e4e9f9d3e3ab42188ebe9ac310bc6b04e9f887a112474f4a378a7e14f451b5167a2d611ea8b2c3f90bca41c47985153874e2e540e65129894a44a28a8c5e924b544fe91590f32291104689f8410a28b14f454951439dde0f8247bc8f711ea142454748f78a1e140447b513f874e04d402481cc8b23160c2c842438bce3f44121425983da096289ec67301a1434e060802485970b2c86951398a822472894c2cb225128262bf8a08a2630e141bb8ef09f131a14180494b8a8214fc4a5467d8cfa3e22423d2590c4d210e42382bd1085253e2a0853d129d44961b986fe84b307bc12c4a29877a28a288ec01101a1103e2da840e94ff00fc53f809a860f00fc18346a9879e1aa47fe511987320e5c49240a980c602a2887c38506ee0c1a63dc07100e631ea883c53f12f143e629f8a8c9e2f0e9c0de8b639e2e2d8c1c850f780de03e287ac29d05323812738c29d053239c2877c0c5039543ae1d78318a1d3221c0eb50e38a7e437e29e8aac9663005459846778cf219da86ec09901f143663e192211fde11ea867c523026206ea1a7c34f07d942de3cb831891db0b1c82848c9919223b2837c3b920dd1d9e04387671f3d42ce1aa822b20822052855c5b7043925f616a8390919325f44644fe19fc229b2603c35f180d0c961ea8c3d057205f216ac32505a919a62a7861085ab041c33482d4a1530b1c78ec3b91e39429e1b381b8a14b08f459680770361032e09480ca8557056415547b38f66277257fc3a915fd34061dd8d0097df0f2c5f74cc999920752172c39505c9427e025828a8197032c0e35045859e4112838c69720e1425e33686daa1071a5c3509212a0e31a8492d4fa78bca3e9a837c75d0f2e30d2833c75b20a3099c1cd8370a09f0e8c8744b178c4a2c5a61ac2c7067230d2826c57f0b6e331280dc58b203541161aa8890994b0f2c11583c111223294195503b858e0ebc7979255063140d60898daa96670cdc599502f840a096a2fec6030bf940b61b3900f8c0e0982028c40d00a1401e34e8fb686370ce418d4fff87822cd27fec2d10655364e1da8d929f9b0eec680868f029e3f327fbc6bd1fed3fae1638fea9fef1b243354feb866e495a169c6e905a60e425eac75910362f527f0c33715053f7e101809704c53f5e0f681ef04b53f2e28f86a50dc53f1610180cd051d3efe0a78c6c9f6f1464809472787ea1c9a7dac14d03313ece1aa832a9eff096c7bf82609f63176c2ca4173879a05ca393c0670e4e267a7cec815070a22427cdc70718790aae167889081470aac0514f8585660ddc1f24f7f808248ea636c3bb0d1e3f344ee478da492057c636878c9ec308dc1584f458b62086a7a1c2d11e8319e47c44bef8eb2206c5f7838517a93cf6352816720be218c6414f2f875e0f7a5eac3c117a92c1e1dc8b069e47013c8874f1d82a60c6c8fd81d48f231e443ae46778cfe1652339c047008a0bfa2b7c6770ade19ca09fc00b027d34267c98d089e230c0c02583009e130f040ea487b878221ea782c3c103ad3c0e206813b09893bc6684804105fd3b7e29481e6817709bc05d90b092fb053c0a5897c9d7718a406982b49c2b04d410983049c0701dc15a4d9396361bca6afc1f103de0aca68bd1fb062d343691483c123b5342617f8cdb0431341611782b49a031a3c37a4cf985921a0433d8af686271bac7da426590360994314922884cb0ee43ac881b03ae0c4c06987a304ca0ada0b7c16f02d20092378ccf300ee0ac2189c3bb0de20c4c0ea4b4b8dd22d2a679c2b70562178c12040a3814645d2678cee707c30e5c1f04ce78eba1d540cc4b8b8d062e2a09cc6830271338e66d919105fd2fbe1e0875910362fba66fc3cf20cd336e17f85bb060533462e485f0999b14140a34139827232fa5b7c3010b6e2dba664c75d0eaa065a412c8250de9331612d826300da3cea660c03f027d2fee0978bfa997f14647784cbb8aa2079a65ac6291779271622d89c482e715440b981e69963181c32e4c6d98da0cb2656c6350df1186e318861a995301a403682b0994b1a240a48ffe98eb31d43ae4ca1821a065a648c4a30d2e19ec5bb4c8d87823ff49144c899c120c3c7134c838a3e13e263fc42f1abd30fe1e08c3e98f70b241944c758eaa066a638c1e300e23bca610ce031b260a8c70a45fd8bfa16520bbcc2102ed31b62f38073047d31961fe853a98c30f044ee81531ff90bae175839098bb0b2434f832a98b301ac0be4c3f84d20ac478e80d30c5230fc0eb4c55878e0f92628c2b70562178c626c06d04813126131825b00da3f4a622c06d21ed30fe7769228987b1a7c4074ae18c462b8226cc50509b130d60a5831a986305240f14c1d8592083c78586e9183930b61d7833b07bd30a60a7868f063930960b881e0970f154c1ea8b8698430b2c08082fe8c33154c7c8880f03c63bcc31486890292034c7824617843e)) (q (ReplayFast.packedGroup 6 0x1ba429981ed0b42165462385bb0412318c4cb8b8d05ee067c08084e321cd2d465a884291a4134ae5898cd29a43091c5fa806717c9347e647806718852e86627806719852d46123825116a22e845f24d1d84a244cc1fc82550dd61ba40f685e1243e16525d0cbed061e303a5c8c5e10c7d2d46123825107120e0c1958a76968309543f485f718012c4e2ef863e8b431bac37481ed07ee16f42ca44038b4212ac22d840293a70a5c31f49ab8b8e172462548cd999e2154661485799ee215466e484d97ca2fa483f8b52904b314c63c907f16e11ff62ce859b19711fe62ea89e11df204423eac06701ad1e7e2cc87f28f3b09ec7cf478580be0a6406b47678e0648423b0c71506b64382394c5d70bc6097206bc5c901ad1c961df8f8d0c5e1d8441246ef82963e3c19c8ce68d6b00bc2d1840683ff00dc2d481fe8cbf09ec3b345758e4a13442ba85150cea200c3ea457180d600fc82e433f861a0cfc3ce865f0fc615c232fc79f0f3a200c3f1919a804f181c01344ed89da4762253c5750ce906de4f08ceb0e821dd2013c6010d6a176436086bb0cbe004c00580110dde013402180271dae08fc12087fd15e2193c32482712296129c8b98f54804f1aec36091b70cbe1bbc02680430ff21ad4361804f060a0124013800b0bb206dc3278649051e1ca43c2884d1aee35cc6a482db04f6261a426c84d0876016c76d8ad91b8d21367408e6d128a3b1a0dbc7f9060a1ff420c84291e6206dc35288cd119e3b548c9844d1aee0b6c69f47fd8ffa213476084371d9d213621d844d1d791ff66b78d6b086635923fcc7f91ade064c69047f9832a063c6e347859a7e399c21d8e648ddf197c00585d90d821aec3778f490eef2e4475e8ea5087e3b02377c65f0dde00f43278041051e1ad4361803f060a1b04265800b236e1aec39489d30eee1e1416c82db1b911e164d5898704f63ad23bbce871d0210b473d47298bb23d22377c5d90cbe002c36086bb10ae1bbc7a487f88cbf18042ec86bb0d82213439487770c921ad48db865f0dde1fe48a787851dae10a415a87fd1d6e39ac73d8de9053a0c344ca86a523b11ff6223802f1ce63a1c3a28df08ff33a942238ec08f0b368c2238d9c8ddf19248db86bb1aca453c6ba8d491a3e0a742148d2b23b240543528d41056a1bba3bbc7771aba35bc21f8d6a8eef1ddc22684471d551dde75784431d9d1ca635d86c10bb21ad430091b7109a197c20987291ade3b048ab84291ce637c40c587f90f0a1234186818b00b23a1c32c91951b460a643a28221005a1ddc73387a120563d123fcc4710c82362c7438b131db11ca630084130d761b042ec86b5236e213432f8729089a06543c2846b08e2190475e8e851b123b4c8ab8029128a39ba3c2c601082646dc36186b50d76126475e91d71d0a19642149157232a37bc5d08e6f067e368402b879d05324312394c6bb1aca1aec8ab8d41085234ac03186010826352439490490c82189468e8d750f0a1dc413c8d3e8e531aec6a091b71a9210a4695830d00c635cc39491950c92347c8ea829904421dd43c582bf04ea09ec5a88d3e8e53126432c465f90ae0fdc20a8413095211647318433087635dc6b591631eea192468e8d731a9235d413e85a10c1218543fc87fd100e1ca489d8d3f03da3d1410c82d7074a19d4148865f1681398e6b7843709323b3a42bc8571ade10c47574857885a10ec6ae484d8d821aec42688571c9a36162168e3297232e44757842b1d9d2e4620c8433235d274e7318e6690fb031423d48578bb21aec2128e3e909b18048db86c30d760fdc209885723b6126443e884d00de47548b2801f07da2e4243ec4990c02176435d862508ee1964147845303da274a426c6bb0d6a3b2430085d90826126420a83f7236e245c43e82db0b52361401984a9229a1dac40386750cbe213460c809b00321d2c92d845308ed2136426898724b609fc76251db8c02104c06388570c02104c8db86c30d7602dc1f68e3f1723180420a83f70d6a1b0403787b701361a9465f81311722213e4278851066e213243ec7e51cc9215e35d885710fa10cc8b18e4690fb1b0435d8e4c90af1aec36085d90c02104c8ed8d8b09320fdc74391f11ce6019c42b86410c4a3b6448b877104f2399a42bc6bb0d823b3c300841307ee11dc295845310fa215a8f8c1ef00da3134879869911062b7432c48578c02176442b49d38bf23d14895863e90af124c20d89d310ae1a5c2ca51db8866180420986bb0932391a8ebc2d704363b528eac6010bb211dc8ec8f5708a61a5c3a551d1805a02128e5c05901093f0e2ea8fc2a36f1aec3618e269073118401a883920a546d6749842d1d1546be755842d1d79469613d81f8a33719d42ba9134a3273b0421490611be20c347394edd8a62130a75aceb51db93b566fc8ed505b63a6a76bd0870d4a418209fc017027d3ad676b84ab1d69398e732842d1cc546461638fbe87bb0cdc1ee510187a61be262ec5db08412fee06a880097730d2c62e4bb586be2ed254ec02d153928be0de8a2e85570d4c155435d86ba2fea48fc121177118ee138863a91030efc8eb4613874e2202113c037044d0de603c891e80070e2c001861306f20a423d3c3bb0f4d2a1e0a491008e3f01c438f474f80ce1d3a0c4c3f3031114362868a870a1e23c2286c5130a1a23d2169c1c105a5) (ReplayFast.packedGroup 6 0x16842ef8bc921aa2f748058ac506161fa47d08fc313e613341af8a170e9e094c62087d91612274c4124c41979e274c58847d984a601c481b808500561f645d189d38512274a5eec059158a0c2c5bf8b47010a0224015818317620bcc1448e5515921fa47d08fc3099a053c5ee80711ed12f262d085df0bc241fc5b48cd720162f2486a807100b22b140428b2b0056027c8d38b9a9777016480b8b8d0fe21cec5628bbb0e9e0e341bd86450efa0a441af88c293e73f0c26685c9210227cc8008bdd17622dfc0389036977716f440e8b3e971b17dc50b4b838bc2332a524c6eb071a0e0c37385e1232a0ac431f4a238efa3dd41484a178e9e094c60049d38dae1972404c6eb0dd20fe47d847d9805200ac586479f8fe63f1a3a7c221201d101623084048d6f331c6558cfb0bc21682278c4e10d610cc621e844919450bf667a843d15e5088e18a84d518f908861238251044213c411182fd23820cc2260cc971956110466e433186620e241c1832900820e34374852d0dce14cc4d584f516821ac42de84130bbe0acc1f384c118e6312c5e48cd3198e0c3414d844b1442330c24a85071445130621c843518a6215c3cf86b687cf325421c8c8e86630cc426085a122d6403425e83e7191e312c6858bc887cf0cc426084bd201a10d44e9837b07120c0c2ef89ab07061af429183e70be21fa43f1874f18d6310c64d8d1f202d1d3e35b8c4117762e346318c69030e0b741ec88e68d6f019c3ec8bbf202e2f5a260c9ab098210bc5e28c47191641543f187e90d6e173e3fe85f0898326ac2e742fd844613c41108251048e095417e89ab09821d3c40485cf991e312c5e48ca30b9e4152404c42f17e11d3e296853309fa01041bd83890b7a45ac209900d095212f4181821d15fe1d3c64f8c6717ba2ec43ff8d1a8e9f0dec1c4830313560e0c194880918862f046478b93193a0c5426a80ff0e9e2924089893a901320245dd8c4b171a318c18884d505ba2922404c30f142e2f6c5c18bc90b360b7433088092061285e50b84d51a1733543ff8b9a942f0c3c54044c193562d0450b8cc722d6323c6258bc919ae134c3a68b9b09821b8217ec2230a5a14cc17e84f72169325e222844b194d31f614d8a20909b2ff42258bf885fb088c278822104a2091c17e8bf917da303c5d98be50882171482a8bf10fc640343f48c0b0b3617c22e7c7e30b3a428217ec06f07f2091c1c4822309e201041c6853706f614cc0f6809901da03bc0e580a7004a042c85a8f490b8215fc819851902820bf43fe85f10fd21f8c42642238b9e108c63e82210b9e10a41fc84f104a2091c12a86eb0dd207b437085bb0b2a17042f08223088a2fc2111cc5318f2325467f8cfb19560c3c14d859d0fe6088a63ec38d0b9e16842f080410b7a104c27d8251085209541bd8c9710aa20741488c7c992f43ec63ecf6d0439173e1238251044213c42e78c970b4214b42998c7d0d4213ca3f6c7ed17e931f664b916b097a31f264bcbf116a310bc5fa45cf87060e242e7832b05ee2d440d3817b18fa325c66cccd9086a11046514cd9998610bc6534c978a5a0e0c0768ef298fb01041c6837b071216f4209900d0606478c10e4b5193562d045fa8a17887210d46298c9519fe215c033879f0115173e2e78b41142e16825a0cb41085e10e46554b41998e11146514a1780820e341bd85330afe1fb4663844508961a8c6518cc305ee45ac42a881d098e0a44341821c8fdb10e45fe45cf871a0e0c3f68c8f18e6312c50b85df0566334c14d8c73191e0dec1c183890d7a1adc35183e719b2335417b83d917360c0c2e74a178b42328c35e844119b2330c1ec80ed0f0e2da23f6c9ab0dd21b9c21784350fda16843588c4706161adc81889d30fe51fb635185df0afe01041c6837b07120bdc35e86b70606087413a89d30fda31bc63b8855103a0a423f6c9ab0be21fb43c582c3142e0f646094a179886326c68f877093a716642cd87fd19da174642a8d128b9f0b7450b44f184aa3002110c2550ba213c41108cca89e3174412a8b410fc6091c62b8c7d1f421b9c033899f20623f0c80b829706163504266901d1a0d08862e8825516821f8c1288c97048e315c63e89d317a21ba437385cf16ea0a6402f89e10442022c2e0830b09e2342a2e7c255048e09442e88c7d07f22d043f18c9718ae274c5e886eb0a6e0e3c29681ed16a2341c07685cf0536088c68e830f1f4e342a68ec5b70cad2d462148d1c93a71bac3738063226a0c3480b85c10442274c68345d196823e843f18251048e1bac1c186e707122fa45a883291a7e172483f8d2b1a421ba429686e70a662f045a780690ba22f746a48bc909ea019c35890170bbe2f5a6a4c5e51fc917465e7852d0a661a2418785d109ee088c5e4829b21462f5a695d07f0b9234ac5e08b4f1a922f74187903104462f2414d919517ad352637383311792019c4cf8fc3202e0a5c266901d17ad34ae2e486eb0dce348603191352016089480b8c9b193e0a5c5894b51848e17dc3f58f2716a217042e48d2113552d465a08be90fc61ba43738b511a7e42141858d411a561794278c4f10d6134ae7d087e3202e42141858225052e1ba43738d2b0d62177c6044d2b8dd61b9c266841d1a5535061288bed16821f8c0458c0e9a7f091c5f24d2187120e0c123825108520cac1fc80410dd6))) (q (q (ReplayFast.packedGroup 6 0x8a4111801b0dd61ba40f682a319b208546618b69199616c417a8594842b002411482230546336400d86eb0dd207b410a85b1083f17ec2ca42f58bae12046694223845201941c6837b01de2fd4111842f17e21f0c42a8290844708a4004806900da01ac03280ef17ea0e0c1c682b100361bac374837b0a5a14cc0f6822317a22efc48b85b10522165442a85d90bae2f1427e842d05ea1b645e7422397ea1bac37481ed0446315c5ad85b10b2a175c2418c5e84472fd41c1838d05621bac374852d071214cc0f6841f16ea2d7c2d885950bb2175c19984fd16fe088c5be441f97ea1bac37481ed180216c42ca85d70906302217ac38307120ccc17a8bd709062d3a17ac41f16b62d8417a8b7e883f107c6218c6718be1354188829d1441107e2418c9b1a320bd626a8a86801301041148065071a0dec04d800907ee161410c821b05ea03bc148841f1682193c67a8ccb085a32ba20fc09b06f60e2427886cd18022d441fb8bf085eb0dec1c484bf19b213c436682bb99960856657842b19c10026032804101360e3429b837b0712002407e82150c5a0aec79142158a6e0e340328041001203f400e809b04520dec1c481ed097e06ac0d782f5016a338c10a42f580ca010404d82290a6e0e3400480fd097e06bc0d5842719b21bac374837b07060e240f680a701b6107c89f8ef119b609d42ca82f517e210ac5fa42f599c231dc6278ba10bae1dc467440fd81de03b4053400980ca010404d818304521bac1c685370dd20dec2968383071214cc0f6802501fa0bd431680ef01da107c16b8a7f021606940ac8ef119b633cc1488595214a21545a08009198e33d463c883b19562dc462985d71ce200d404e81eb0e4d00263458c4b16562da46518b9b03d6017c1f984ad00111a2e2168b2716ca311c6378b97006202740f582990e4d18b60328041013608a429984bf1e461e948b545a1889610cc66544bf897e1684663842b19b9168621f842d198512fe6518ca7086632aa20fc065071a0dec10a821b0b6e0a4217ac4270356042a114c22917e20a8e032838d06f60a8a15dd00d09e10a8e3e191e31eb908a61fc86eb071a14dc374838f0a5a0e0c373838903da0fcc25f859d08920bd41108fa70b2a17042f085a100a601e403a806f083e2b3c19982bb158e2b6c5828afd062a0a8c0f58a21144e08a4315868b1021168625f844903da0bd411084450882168456d86e90dd60fe42ca85e10a5a14dc1c78fa7160a2bcc03283830712108c5678333062a12be57e8adb071a0e0c15984af15bd16860f686e90dd60fe42ca85e10b820884032838d0a6e0e2429980410136086413a85a1084e06ac0d7810b004a02d405380ed216a313c5e68b9f192613343a645a199ba33ec0768b7118f2314c2bec05f0ee113c60d581af06050bd625f8445089216ec2db857f0b3a0fcc1c183891fca44b4029807900f601bc5678adb15e62be45808ac70b92292457e8609054613c458286c506520bd2278c1eb0cc20c542be877b045112fe60081ed0b622022257c29b13290bd637486e70bca13c2032c2f5202a01945fa42218dd61ba41fc8ff680cb08840328ad2846b11f457e85e30dd61b9c23f863f055e2b1a032c06505ea09246004065887a17dc17a84af0b42179c11a82330dd61ba42de83f71f8210f42e387e91f420c8c26687f10e76019423e8c0880cb016c0428029005601940a48089030605f425f81010efa2e7a032c62d168e0194588462d8c5a01943be8cee8c5b1df45e644bf961a3da458844af887a016c17a8245095e322c581802f0c5912be21e84af005e49e2257c4af19721adc0c18195031e062c6558b97178a12fc7a946b7887a45fa2e7c6e90dce179c19386b0895f2fc4257843d202112be2cd843d20e90bd65f2822105ea2b4a1ffcaef08962bca17aca17095e1f8c3f482f5087a2e3217ac4af0fc61fa43b98f27142e1d3c3ec85cf05ea0ffc4e98cdd0d6e113c7b845cf8ffa0bd62e786e905ea16ec34384a9144616742249038944732ac4e9c4511e7d1ff666885990bee11445a48cf68fb312bc3f187e90ef21cec50b85c90e9e1b443fe85f100b216642cd87d91a26113c562904716851ff63a786d1095e1f8c3f48a170b9f17242e744af80b2285c3a784af089e112421e835f13a631bc3fe8c7693a741fc80b89d30ffa328c5248cb68ffb1ff446149d399d2330c8ca8b6c8ffb013c1c6837b14451f662cc859b1a262d2467644af942e1d3c25787d90ffa3cfa3ecc02f13a512be50b87d915921ff42578c0a8ffb01643a78a170fb22fa43f8873b0fd23e8480b907f0b9242141858535052e32dc5b287fd20162f140388b0919463f0c2669037010a00ac5cb4b098dd61b9c5c847fd996e1bac3738b13197912be50b87d915921fac79387fd095e40e2564c7fd053d274e2ce86e905ea16ec34384a9080e3c7c14f47d997d2016450b85c90e9e094c80b87d913a60bd41798d15175a166c01589f38be641cc8e549d380b2405c83f8b7d0b7a0fdc2e490850dd614dc1c7852d03da27cc68c8fa719a643545628089167e0a246878ac90fd23e847e1814f17ae01c44e949f380b2405c83f8b7d0b421a2480585eb17ae01d44e98b3f21aa2b124e9c0590512027c6878f67159204043f88bad0e7600ac04247d9942e17dc50b874f0b920164842907f1776) (ReplayFast.packedGroup 6 0x11cc36a8c13001231042d18c770b7e227c22d84031bf20fe401d92688807116c004844118c630e4201886f8dae30aa22dc00700120e341bd828d0dd61ba46178ce104f6116c4fe886f0856195c5c18594913f001c29b847300120e341bd828d0dd61ba42e08595113e30bc670827b08b621ba44fc1ef0b8a17246348c4f08b6227a63bc6cb182531a622084c10d8a33ba631c5a3007609ec88a4c4199ca340c22086cb000e340c00486eb0dd216fc6898c410b8217242ca81ef18b531060048c330076175c36b8cf68dab1b546094bd784fa2c623bdc9950ef62f5c6208bd2932b26544c4829b18a91ff63fe8c7698ab002461b827b1a1d263e4c5841b131d310614d827b13092f762dc822097a3149c36884c8961b272c4cc8bc112b119ce19e8b0c8387001c1e5826905923c2c5d281c3000619cc0128c7b1ec12f361c2837705fd1f1613c87c49793001c05b90d2978b001c05e909291f302cc09e48f791ee23e254ac0070b6e4662548c00f2005198e3318ffc91f32a4454a850511f12f064408eed1f192efe1a4912e977703849244bb9903622025d0c0e107a23cca3b3c395174110fe3ac881b1dc210fc3b34ba1867a0f7a5cfc3d123892e362a88b08916f14b42b348b381a643d461048a581860a2a420c3c1106520e62d18838905f1c5482743f9801237e413d8c7687ef0e345c64023886a113c6a9401b8e26159a003c3f7116e001c28e8713173e0fe4011801b105e22944598bb90a9a21040bc8ba097730fdc45b856707ee126c45b4bad879a078a5d0c14d0836373a5cfc3f7116e1494003417381c205ca5cbc09920592e462ce803b1e412c260708b08971b00241464b7d80120e341bd828c961b45d4777927a91530ea45864837887a35521fbc3f7106d121620d848487ef0fdc454485d87a621725b8c3d5057122a629f88a896db045c3774b61874641921f4c6c30cb90e7e1cf870f07920fa25a8cf8d01aa12444004b118012444257dc6830a462bea586c0c31e2922762008dac8f070af41fdc26701aa1e0a1fbc3fb07ee1264062847490bb18e415b435b873e0d6c62a485b818a07321a2c39f06891dde16483cf10b9132e2188d36868b0b241a28302887f052434484f883530f3c5dc401384aa086a003c8a5000e2c3438a91e50036004c7e7809a800f22740d4870110b6132c219843f0eee001c5a8477790b6132c21c843f03520fdc3298e2e89970fdc21f83f91c5110fe0d4870110b610b4222843f07f2001c71c41a990b61ddc5b084cb03522c425afc3d91c1d140e70c83d91c19132e5b68b5e83532c3400d81a90026448c42d83f907ee1b3c361849b099613e42814b6d888a10b41fc8e3896c3216c58683f91622095c5af842d088a38e25afc3f907ee38bc21c8e2896232c4442d83f91c7e0fdc6c24b1190b60fe45888e1b07ee10b470c4b1187b20fdc588842d1c192c461fc8e0e8eef216c3bb83f9085a10fc71a477787f20fdc3bb885b161a2d445af8b110026006c586885b07f20fdc89181a90d9e1b0c27c84cb0ad2140a5afcb5107f20fdc12b8b1196220f6473b84331cf12d461fc83f716a23a842258e9c96a310e42198ea696230fe41fb91b508663a2242dc85b0c0e2c425a7c27b02212c461fb8e2d162210bc7244b1187f238da458c3a120c922b674f843b08a2111c75048ab885a10e46ac4503915622c428188ac961b0fdc5868b11087610b46974b13888a358a588cb0d16220fe41fb84471c512c461fc8d30961b0fe41fb8e2d1c6e10c469a4b0987a23bca1f8c47d1cb1001e1fc80071c6a194c71f400796120fc400d8013086210b45868e471c9a34f401386cd0db2398472f8e270b4e198458886490c9e026c2138e5b1cae03b40c18ddf1b36017418884d5000d2c467138255049e38047048c89007640c477c914c961b2c2421686d30ca63902584c3f71c66194c71547f5889231fa3b0c39f0ec10c963838324896314c4239440989621022198c4490b3a0cc232fc5a50cbd19d66c38df904f23a0a2bcc59b04fa17c43f587f5100618542bc867495d301b40d4408580aa113c0424ac980ae2b22569c7e31f424344842415180b600b40a84ac9805a062c043485184b22142524c3a3239902ae22e80aa806b168c01a4a239492392472084351c6d069607481a5035e03bc80a909509f2288c563c9c709a72b1c6e784d31c792b1e26884cf1bb929fe23f8d988f3b16943ce4a499492390c21c8e349493112c2198e38944738dc6ca847f1c81101e01d84069443013c004871b2311285e2f386e093e742045e049d386963db2257cb05061e12ba4ddc229098d2046665847d1a0d1ff623e8c848fb317244f9477d8dae331a3bdc315181d1c9e0d7809a88071c9c201474f8bb232da393cf270fd6407a35bc29b0a691a2e14b829b10c62b6a316c059228d176680a8a488baf3e5c7d444058bc618fa01ac03508091616036832101da33cc59644f182fe2702198c7eb1e4e0cc2256c71513750cc601782a3a2ba40e2032c05b0056063c0434009801201944e4422980964562004c2a3095a0194791916b001208a4198906917ea2b4c21d8bfc895b00241148bf515a610c45f8433186f60e24299868315d2131a151c2a318010bd61988aeb085e2b9a151c2290012088e5fa843d15a508567d78aef087a330a004c00900d2)) (q (ReplayFast.packedGroup 6 0x32020f4c06d049e06aa07ec00918760b645d840d781ae1b5460040d781fa2fa40f48c130d961afc36b83ff01ae114422f8cff18a617642e28cfb0fe61ada06bcc1301fa2fa400486d503d201fc12e80d70c960e341c182b3133207ac25643f580b247420f5c37b057a262c32883f683d303f45f480d70daa304c0f485d900121b2c35f83ff08b603bc0f58b4718ce0fe461d41eb8bb20ffc1c68383056600242e285f10fd607ac7ad83f5182d07ae2e2838d06f6002414583ff0bb21fac3f48f5b0fc61944250858503d6460c7cf8b3f0002405a0f5c1eb001230dc61c829b0c121984430903e8b0b0024619918301de2cea22dc3ff071a0e0c159800915b609745828afd160207ac2e4868b0cc217c442487eb207e19443048af883d32fa407e80d7182607a436586d707fe116c4d580090b0a309c2f887eb1eb616822c2c9ab001214dc2968533087230ac2f887eb0fd23d6c3f19183104a03a441d43f3801230ac13d8857168107a65f480fd01ae1b5460986cb0d7e1b5c1ff83f30fd21f8c0f48b0518ce41fc0768b7e83d314cc29684f303d200241f987eb0fd23d6c2c28c270b43460c0778b2a8b0b3e843f1858501da20922c2c009099e3f0c60b80ef07eb460c58e41e9801209745758af3099e271a07ecbe901ae123436a8c1300121afc07e90150b0a2b5c5828aeb03d2167c2e283f508b61b2c36b8fe916022bcc3f587e90cc2133c7d0903d207e1a4c348841d0776018431587c88b0b304c80a845f18261afc36b800917c2303c5fa8bfd0b3e400480c900488b7116c575445f88a210f43be445b88722d9207ec24b01de03f41c6838301da116c4318fbb034a1b5c5a0445b8c960ada07ec00704962ba403681ef071a14dc1c183890a66010c2c280fd21d9100e82887ac87ff00242cf859b18710fce14f85f50b8a319a15dc3ff089e114466e42af84961c9a06bc0d717d108d666c82ba81af1b54609853307e6100c11a804301ae411c9018643055e116c125806d15d2026c0d786cb098d116e29b852d0a66116c59b8b2f08962e0a22dc38d07060acc004845b08be37e4617844b10dd117e5f282790536279222dc0091a0e30dc62f859f07f3460c2e49102855f1b541f980d7208e304c32181a58cde30246008f631629035e1f98235008614dc1fc85a108b6035c1258ae9013606bc0d28477055d116e29683831de6001c02184030dd614dc374852d07061b9c07080e901b211dc25081e3082621ac50189df02de15fc928862f13ea18fc4ff86b10d1e346206bc3f90daa0fcc3378403071a0e0c37380d7052e0acc158862901a6465422d827b1a06333c62d859f0fa9116e5018d0d12b9035e36a83f3046a19bc2d083f90806117c06b845b224e175c14c847f13be09ec66745d788fe312a06bd12701ad117e29b80e908ee12844fe8c0517f2117c58a40d78dce2dd45ad8b7916d2167c13d806701ae280c5e0895c8b430fe411a838d0a5a0e0c373806d00d601a40f382b1011e2c3222dcce1189e167c3c243f998261b541f9823508b619bc037806d0b420e341c18069056214b403584030a66023c36b83f909ea26144c7829916d1116e60986d50dae116a2d0cc57189610d4627445ba24e288a1fcc3f904f6168467b42af8a6642ea11ac3f308061b54609800908b616642eb82351bf230bc56b8c27089e262c32b825d08fe0abc5ab4235801218b410a898b04ba17dc3f58f5b0f6a00b4577823515d51c762e390fc8c5b33846818af5199616940a8c43702a1175e2cc84030dd616d482386270c86175c4088ce08baf001c2eb80090dd21b9c10a886b1406262c92d825d0b8208bc87e89df0fd618bc7ad9183167d175e004862c8b3300242cc90470c86175c316cdf9184e11f461b45d784f22cdc5618bd91655166600483f9098216646198d0317b2333a2ccc00709821284024800904f630bc613844f0b3229542e3805b131a1fa43f8847d00561cec62a847f171202245ab809f055e097460b885315a63bd45db42af8dd61b9c2f182af0c7d13060048ad704f62be222dcc130daa116c1f943f987f2339222dc45b0cae465407c44a1801212845eb8c32894309ec13c8b3a88b7100c00486eb0dd216d482386270c86454412e845b094237e45978ce9189e0a6c3e244a1871a0e0c15984c100122b6c60b8c5f09422c72260c0090b9213042eb8ad7186e2c64227829b005218b22ebc59f04f22c9c56144c193162614227829b15f9116e0048c2f15ea2cdc6838c5704f22ce2201c009071a0dec145904707ed0fce36a8c010806304c00486eb07e637e4653803b0c8633a42e184c108b62e4422c86270b6633b42eb871c898300246fc8ca700760e341bd827505161ed43b48f5b0f161fac83c844915de1304627829b057d1c7636b8cdc87e7100c6098bf10c8630241f9866f80122f821f9c5c3088216743758b9121fa11643f587e91eb6044413a86270b66302c01d8f5b03fa3c9c20381e907e61b9c3378aab0c561c725c1c6d710752d9636b8af2964f113c44fc02d0fb11306003803d071214cc0f7824b15d201b4891810b0169100e36a8c130012100c26086cb0b7d1306657845b000e32bc0048c23196609ec2d28ca70a6e11cc1c6837b051a1bac37489fd10d6262c22f86570b2a1ca45938fc101d2311c3c28b6488b71b5c26044038a6e) (ReplayFast.packedGroup 6 0x3ce20fec0070a6614dc004852d215e03f40f786eb0dd21b9c27989c7154e1b842dc8fc10b2a30dc117853883f7097c14980010a6614dc004852d215e03f406b83e5022208842f6837b071207ec34484f314b2461437041fb84be000400480d7022208840f786eb06f60e2461d85e70fce0c0452d40fd8012133426784d11876173c5db4001800e035c1f2825f022208840f780090dd61ba41bd852d0dce0e24299859f000216e477d859505fe17042f385f509e61fac7ad80fd1352297452c81fd046600dc522868f176103f600380d704be088437486eb03de044400085b90b2a3bec299852d0bce13cc14980fd07ce323c16c8b9a81fb03f464f4001800e0f9406b825f022207bc2f686eb0dd200042da8a170b29000606b83e50b3e097c14982210bda07ec64c8ccf1a26171c7f482db0fd61fa47ad8fa10dc207f4840800117a6107426685ce83f700241c4837b01ae0c041f2859f04be0a4c08882210576117c1fc85c71fd201343f587e90fe23d6c7d0873b03f642045f6800703de0b6c54e8b4317b62c0403b8101033e23e401242bb80120e241bd80d706020f9411085ed0dc21a2415d83f713d10aee373822114ba304c13d8715149a0ed467892108527044411083e501ae002429b852d0a6630ac64a859f05fa331c7f487eb1eb63e645d18efb19fa12b48a681f9006620ec82382ba8223088412f83e501ae0a4c6559015001230ac2cf86e9198e29d47f482d7095a1fac7938f5b080e044425486870b660aee67b827b18f10a4e11083e501ae304c17e866f17e20a4c64785c70b3e0c7c7f4829515c61fac3f48b9306523e844f942938b3e46a415d83f3063e33541ac803b0b3e1ba47938f5b080e04440fe84a905ae1a1c2d98293199d0fce296853315d62c0435984f3160a0f9e2678aa485770aec5fa43598fd640143598cd68577446c8d4859f0dd2171c53a8fe905ae1fac3f48f271f42101c84084a906b22ebc35986870b660aea1accbb3065304040cf803f0a5d0bf680a825e85772ea45c78bb10b8a318a110c25f07ca0d6460980d707ca097c110866d0012166c15d8c2b095a405466385c72206331c21a85ed05fa002461581f907e631e215dc2210cda00242cd84510872112c80a8c2709822bac6618855199e192c66985c320121fac7ad81f9052709ec639422183de0a4c64a83e7193a111411085b919150a4e15d829303de0ca421c844b088a116c20f84a10b4208844668b408b4316e42d98cb2894333b42e88cb888b7111421c81ef08b608843a785b90bb2345222dc0070dd61ba45a08cd519a616e47e0441f865210e400485c3202a2d0466a8c271df62e6c8048f5f1f310ca667e832906b340545a04329800e0024615859f03de1bac37485b91df616545d185c122090aee0f78451087a112467e8cc717ba32aa149c1ef15e62c0421c844515d62f74573425f87ca17b406b8c1300120e341bd838906b2097c25082bb083e116c19485d715ae2bcc580844515ce16e477d8651103a0bfc5658af915860a4c2d045d780120e3429b837b0a5a0e242998451089230ac67e8cab0b723bec328881d05fe2e8c67b82931076168616c827f130d116e64a845115c5107e56d845118a50ca6004838906f619b418085ed04be0e0c22d8ad715e60b6c21c841f15d610a41948acf061a269222dc00907120dec336830108a210f46158cc7005a12b48a6845b0eca10a43f19055179d12861f285ed01ae00241ac825f13910d661f285ed01ae304c004837b07060e2412d8585094215c417f87ed17c22f945f68b8508520b641958359181d12861c18389065200242f6825b071a0dec4268bb317d22f945f680ef0ca20c3414584a11311161606b800907ca17b412d89c88ac70cdc79744c1895a10e422f44ad992a0b6c67e44ab97da0b6c605445f99aa0b6c647445b87120e0c1958c9518a60d6467f441f960a2b8c1c1838915b60cac1ac43e59802304c1f286d30dd2304c06b845b0d8e0024375838d06f614cc2b1841f0b5e16b4261828d095a31e4643845f15be31bc255844714ad12b600484c1095a16146158c23088e2722256c4ad139116162c2827b19ee32cc6898447235116164c5898705b632e42238cfc898300245718ad709822b54580441f8dd21bac2b186bb08b600241c6837b07060e24323841f03de357c195864d0e2a0a342c2884310a116164278c6a883f001c37486eb083d158e00382590bf912b664a8c8b088e2b8a22dc00906f60e2422d43e59802035c609800906f60e241f2845b8d8e0c021f2cc1301ae30041f286d30d8e0dec299845b0b5e010c8658415098e067c8778fec88b7001c1bd86e9095a0024375838d0a6e193432986010c0e17ec146847308b615c42ca81eb1dc6007c88e43e59826035c2b186bb07c9158e3698c1289ef0cec7ff44ad8da612b225fc03f00d604040be8563028512b616b86c707f200fc1bd85330d7612b40cf81011fda050c87790cb098512b616b83e488bf00246358c1b05b6321a1f2c0070a6614b427b87b707120e0c19681e306f60f9400486eb071a1ba4323864d0ca6180430385fb16b20a3462685950e96007c0738d8f08be1ff4639445f87120e0c196877b109e310a1fcc00907f2307c61c82dd1711116e4f48865101212fa1fccfad05b60b7c5c941eb8012128460d8b2104fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x202634f8bbd187a1c84314895b0f06268a3fec0c718051fb61d488a48ba3174493d441786be105a3f3c033110a3e7a3eac8b31842365c14d8d9080c7018c80b8e592016393a3d1c3b316662c1a172c337058e0b92349c1ef03e21a4a3cfc3fd237d1dee32282b48e9f0d5c79e469387a61a4a386c707101d1aee61881988cef0d1c33b46918a9a078a326c54b0e1917463d5875910361df22b0c2590ac109f6348827d1afd15862b0835f0d6d158635d874f0ba221cc41688930c9a0d5444a8561058e3cbc3d5875910ce20fc3bd888904ce1e8a326c1ed1c1637d413d8fd71c4e1934710427d84fa1e7a2b0c3af076215843bd88768f3f35ec13d8d7c8f0b0af41ed477d9e0a3aec914456187660ebc41e45178a92145c2b0477b83de07c41e887108e9f0e541cb88648e971c0c45c472786c61ada35dc7150d751c7e089882c8e23038415846ff893203ea35dcfcf10b1105e20b920f0d7622ba20bc6f7002200849008521028648bc45388930dee20b42c38011082e22bc08b8dad0802228a37bc25910b116161b3858484b30d9c04c82588dab1a3c78e46bd8d1e0c6a35dc5451069165e0a6859682cf059c82f46b78c0e3f5a355c37110bd1a9e2a790068d2718e4159469184fa37ec13c8e1284fb09fc13e8df28ba320b4449833d11350c6e163831a81930cdc85440b9879609a415b81bd07520e4416782d10ba202e406480248d1718e437f467784563daa337c8ab1aa50fde15b8d5f07cd0bf616481c30dd200241fb82fd0601198635290b28ca7221c0ea462d95f63d7460c462b848e31322fbc015001617da304c54d092d122e20d848a8bfb0f4407081de8bf30af47d245f78a9a101406e81e08bdf036400345e78d561a9c0f545d98e061d9a2e8c2690ba1175e1348f330ba30ac478a8a950515173e20d84d68b97152c38883c90df517160ce875707bd16fe5dc87aa8b43153c37b45998a9a418c00381e28b2f0ecc2cacce703a9163620d8dea8b0b02640dd453997f63e3229bc14d19990a1e1908b2c850b0a1414383908a671a940b38c8288cf16d484e8fb908cd14be13e80b08a23027c022800689df3bcc1b981ca89d316241a582c90b1615fc15d44d18d3e21fa267c60b0c4d130603a8f4a895f41fc7de91aa895b1c4c5f94497892e159a255c15902c62f22003c0071de907ce00381f2894f001c8a944a1800e433a22fc00716c5116e0038f16883f001c5ca4407800e19da0b7c00702dd1016003880a87ff001c83843f9800e420a1f9c00719f10f9e0038b7a87cb001c5aa4389800e240a1b6c0070b950d660038c1c8647001c44c431f800e17e2187c00711050bfe003919885fb001c1b642f5800e163216cc00724250aee0038af68527001c56e428d800e2b9212fc00715e108f600392508263001c0984235800e496a111c0071e6902d600380b48443001c38f4215800e42f20fec0071f9107ee0038fc083d7001c2ca4025800e00920d2c443138904462cf908c81fb3d247a5858909de13a42338413081e003422b8f7281af153c34e86f68117166c25385ee80c3012c88940138082004a000c00118261af404580fd01ae0f9403080010bda00241bd838307120cac12d811117ca069403481ab05fe2e145f08bed0a22303a0d2c5c9001208548ca81a5089e324c6fc8cef0b3e1e7a0d2c0090bda096c1c48383065612bc571411180c22f9460980d7001201841f285ed04b60e241c1832b00120e341bd8bed17d2303c187864b0ca20acc14689948117035c1f280610002304c36483ff0d7a2f945f68b53181e172402f87f3011503f62c2806187ca17b406b80090222098c0f580fd173a178c03086e7139626643178c0881fb0f942f680d700120444131806103d614b41c186e7071203f403981e71619044603083e5202a17b40d2811101de2fd4604847d17f106960f581fc822306945f440618012035c0008c130d9201841f28111202a07ea0fec6eb0dce1012088cc1307ca000436483ff0d7a192c32881110be21fac7ad800917d22f848d28c0483f72fd421a8bf883d7001c0008c130d920f9480a86eb0dd207ec0f582211f8207f45f4422187ca088417a89c88443304c1f285ed01ae0e0c1bd80090712000436483010d7a0e3411083f9097a01347c38415240615fc32b8b5908da0cb40e5916c84430f9411189a883d7001c1c180d703f600241c4800118261b241f281ef0bda1bac1c686e90a6601b40d58235056e07ac84780430216416a0f5c37b00da00040d580d707f200241c4830118260f9480a85ed0a6613240f58651044107ae1bd83e50bda00241c68537051a195c07781eb08f227b44f489eb08022fc211ac0070d921af47e085e3189a0cb484786430b7d07f62f68009071a0dec321864b051a16fc10a8599131507ee60980d707ca000411781fb071a0e0c15b81fd00120e241bd86c90602018400383e5202a1ba437581ef0b2a17b432b85b5044308d452d41fd8bda0024076826283f708ac80a919f1826192c5fa8bf908fe2d4a088c5c50b86346207ed0f3065a08f2000c25f202a0002030c4ab17c1000600382930222088412f81ef07ca17b406b80090dd614dc374852d0a66000485785c701fa07ec0fe85e70b2a1f9c2cb83f91fd201343f48fa121020c8c20e8bb715ae014c0308fd1064e04040cf8b5716f6) (ReplayFast.packedGroup 6 0x5421fac3f51c490afe0ca818f1c9641a46da4111800a385a055c51b098100160028e3d022234ec3f28e51015636648ca8e59053603a43e28d808157044469d80051c7a02ac71887e51ca20a6483f87c50eea36043c59047057e1d0613d8e548bab03b469d40ab822234ec2ea8d9901561bf60768e44815717546cc81111a761bf405589868dfb001471e81111a7601bc22086fc8bab044469d80051c7a01bc2ea8e4514621bf67ab8e508bab044469d85d501de36022eac05f022234ec0028e3d23621d943f19017044b426c72c41118baa39441128e31005a001471e81110a6917561128e310b5600b422487d88ad71914722422580b2001471e82251ca215ac80b907f1cb246546cc456b805a1dcc7ad91830f3a089e6c090471ca908960168059044e17546cc829922e21cd43998f5b0fc61e741128e550ad6411c89d8d808bab00142bed14f1c79089e0028e3d044e14d68a78d98844f14d4725844d044e391229ac0051c7a176c01686fd1bba1d14161c6d91c49044614c82c30f3a39540888e510c82193c72c8e45088622ba088c5c90892044429a43f58db2392a161c0590eca1db43f1873b202e41fc8b88e591ca2110c12bc6491c89089e0028e3d229e36648b18d8104f215f44c54005913e0fd40028d3b005a10dc218843b1c8a38c472590691b6a1b6469d8e25031e19244a28e58800b0fd40028e310856263a0dbcf5b229a02c63668e5c800b0fd444f85d500ce010c86585af082a116425481b71c8a10cc725900d20d239746da8037044e1d943b487e30e821e2c4f090851b3203a40348d8104f202c400287490306026c12b8e2506760b0a1fac3f51a7625b44c743f587ea264c72243f5805a227c23e8e5907ea1cd47ad87f8932700b444f89930eca26663ce89958c9e39524c9c0670fc6405c4c5c6491cb1227e728859f1326262c44f8d3a931739444c985d512da3914566898a9327394421e84351a76263e0db8e44931739444c5843d036e34ea4c5cd810baa262c69d898f0fc622340758d98931f167c814498b8b3e435c4c4c7e301d241fc6cc496d8baa11fc6cc896d1ca22b344c3496d88fe36644b6898781d236024c2cefb1cb925b623e8e59015609e471890cb08b225b43b487f70c8215b472a496d80661fe63ce86411ca906de2ea80ef01da36046cc8279006627840db87f90ee611647188f5b21961ed4728495d88fa120c72280ed1b31240e27c8ac691f3366403988cd88fa22ce7ab8e3c915f0fd47de86048b87170c0f7844f08fa45a42f98e3d00ae1fc46ee873b0a2202246da81912112138c72548aba102377229dc191031a36d42888ddc85a31a64168832c804f1b7c01386e48967104c20a8463096614ea453c02f088e41aa452c00f001605f244cc04122810fbe1f782511375000e0e080b50005222638188fa817309a440a80b90baf471c17ec48113ad02e61e5925304d20ac411b85d7111222640018391074220544e083cb24a609a415882370bae222444c80b91e660bf440a88a5076626c448e848113ae483424d88d901ea044c19e807f199205240a6832d0d4a2752452c269102a256a451c28f1e4611ea44cc3cb04d2494c15882371112031c05c8815139a151c48e4889879609a41588f330dd21bac5be862303f5175e1e58375059e0b4405a85d685fb0e9417e48878c6a3fc2442c7070a462ef41ab869f0c6218d420386de90fb126443e485f872a217a1f9c34b07e50a1600482848ce70e54339406180120182204c0390811220e21d88aa8feb11043fa487f80b22b1243bc339232121be2e1900890d700248b04867801228ca432c0092225059e1ab81668d170f4c345477786961dda16fc24b15d107fe16f81fe87130dfc1c445b180124482268c70909a1004e2d880128c3f187c58f4619876e1862430cc7112d90aee1e582ba90bf0cdc81d43f387960fca42bc21f150d214e1ca8fea8b5b16b4826435986960d62428c03323451e9629187a488232c2c208484f877230d2426c3571f950e261c6838886db1c1c1b648498926210e289855c907b153c2f386fa9077124c2ae481185a219aa379cbef0f55156e1e4870b05711206379895b0ab614f44e88ebf0a82247406282e310d22c8c4e088d913620ecc1ca833d0ca619cc0a489d509021a9c4ed44818de6256c75f8541123a0b8c4e083b30a7a27440628b23136221a446c855b0ece1eac3ac81d701a6206c914862909023e344d1880ba02a0ad2240c6f312b63afc2a0891d05c6270429e89d1018a2c8c4d8886911b2156c1d987670f56206c914875903ae1ec43c983950ce6275421f84ff09021572379c55b0a82247429e89d110b23afc06282e310d22c8c4e088d9245e43bc4d88137024a0dcc1bb85ef13b60ed43b387ab1036220437989a30c520fda2f7cf950bde436a404c269162d156e2ad85598ab227022adcebf0a820b8c48e45599d7e150448e85591dca264a2acc55702fe0f5c380853d13a23afc2a0891d101215642ad83611015156e1eb8b0b06d115662ab817f0e0220244dc83af072e15642ad853d13a23afc2a0891d1022236419d8b0b136220ec1ed82bd1346126431c87211d2e1b0432d483b858e0ebc3d587ad0eb2414443389a31096256a408c523025a2bfc4c98809137220444d8882598321f0c57d4811866e387a405c86906d1)) (q (ReplayFast.packedGroup 6 0x36048ca85110a76134c28a404f9c4a004c77d8e5d0b36013402780690222381c1258e171a7600b402b84bd1f0e480c22c8e550f3a09ec3b48f5b0fee1fac30a85730be5015e027824b1a7600b470b80690026392c0428ddd00ae06348ce865f044d02160f7804d020224640d08077064205f40128551010a12e480a84f2810b01347c38a2f1f2501a60278037049601a469d404f809e34ec0888e07139201a621e80fc809f004c16f80378222381a018c5bd0451004e0098e16805740547034013815638f40098e51015a00c426680ab1c7a02146cc802b00d200dc6ff85bd009e004c728900d1f56146c72e809b0b3603b41238e451c0e10d452a90191f8500c60558e3d005602146cc80131ca203b4722843500263944015810f201a39742cd80ab1c7a171c2f980371bfe16f4015810f1f5612a40428d9900d2013c6da87eb0fd21d1c054821b0136423c16b818301d237746c080ff0062046a054c7e300263944015810f201a39742cd80371bfe3d7422c85bd1f5612a40558e3d0b8e013c0428d991b6a30346078251048e389470382dd015226248188ddd1b020c2c0d3857902f639540ee8466821f02ac71e80131ca202b67258439005600dc6ff85bd009e36d48b580ad07de38940c9810f013223f2087cf6d043502b601b8dff22d612a40558e3d002639447258439010a366401580690b7a013c25b8e5d0b361b8412891230436026c6ee82d7030615d2055c02b006e37fc2de80851b32004c7288db5232a13ec72c80ed1c8a02ac725844b216a392c25484cd093a0fbc71281931e9e3dc2055c5bd084a17a470384fb0b8201a402780ab0982026c26684e304a237743a68e24805700dc6ff80851b32004c7288db5181a303c69d802b015a043c71e8151089e11447ae8e451c96118c26e84c082a334ec703805922fa3942087cd3b015a381c02c80131ca236d40158b44815b004c7288db5005602b472a810f131a38f2087c08510ea3662056c0371bfe02146cc80131ca236d40568e5905420914712818f0c8a3914227917e815b004c72880371bfe02b439d87f11692463c72240ad8026394401b8dff1b6a02b45a48e44815b113c23e810f011238f46ee818f22de389201bc0851b32004c7288db5006e00142cf8e07015a34ec0fb8e550b6a05443f58f5b23061ed46c0827508e203ac2678e450b8639620a8cd3b1ca2085c0a88e3c842f001443a8e0683ef34ec0028e071ca200dc3ce8f5b0fd6054443a8e3c82a310f438e40ad800a381c72880ad1eb61fac43a81511c7902b68c18986810b02146ff80051c0e36d401b80ad1caa1e747ad87eb0026394407e81518b3e171c2f840ad810a37fc0028e07002639446da8037015a0a7472c85e3052e167c2da90471b0202748c182790fce1db422c873b0826002c021823f1e7634ec131810f06423772056c0051c0e1f146c080ad01fb405471e40ad8b8e167c8238e5522061e72042c0d3002639446da85bd010a00c40158d811a7603f4703829920fe1f8c3f480ad1c7a11fc40e8e4481fb16f40278c0d02a102162de804f181a021469d80fd02a3091c0368a2102a22c4207ec0851a7616f406980131ca2381c14c907f0ee61f8c39187e9015a38f423f8e4510aa3d7440e8e5508b2360404e852e815b004c7288e070b9216f40278c0d181e13ec212806f0bc23d7472c82b5015a07dc2f8886f0b36395407e8e5c83ef389470380131ca236d46ee832f030e0c343ff88e31cba40340da40ad80de0944891821904360b2c0fe82ef23c502162de804f002639446da8c0d181e02b40c78185032238946ee8e4b03ee381c83f87790e7602148e58e45087a12cc71e84df236507de190824522de01dc12081519c7a178c02940ad895e381c7ae90151c7a263423f8e5508d63912009cdb50026366470b80ad1c7a1f9469d802b22ae381c0028dff009e3d5c8b58079095237740c280ff0e8a043c712873504a61d1c8458f44815b004c6cc80ad00ce3912056c01314fd02062b7856d0fee2012033c64900a7120c72c40139b6a004c038806900ea01cc6ee8d3b1c7a381c70b802b00a602b472590251cba0b0c01580ad0102392a009cdb5181a05446ff886b1c0e3d5c71e801300ce392c8b584bb1cba385c0fb825504a634ec712802b01030b7415f80810e721e8436983431cc107de0a88dff009e004c7258e17181a21ac7038f571c7a019c88f827503ee1dc472c41f79c2e013c32390bf0db2398404d8e2507da34ec15f83d911a1004e7ab8e3d1c2e05446ff80131a7630344358e071b6a0644015805909fe303c05687c10876377426680870e661f8c3028e5904ae016404387330fc640c4185899f052e41b40ee81db009e12340fb8253037603ec234886083ef447c7a283a501f60364141845e802713fc02782550136004c8b583610fca38f44ae8e590c8e1a0c36f41519b6a04447038e1702a239148b1914f1b0238f410b8e4b0baa09e401b819100b62b640408e5d0e6a3d6c0fb86cf1c49085e13c8037070234ec02d844d049a389415f821682a336d408881511c0d11361c08d3b0bba090436686d90616397471282bf0fad05460a88e4b1c2e113469d824f0fca0a841f88e3c889b123401b807f089a064407d8089208e1cd472a8f5b0f3905462468e17070234ec07d904722ae395471e85a504f6) (ReplayFast.packedGroup 6 0x1f9471e4013805e34ec009802d1c0d00a60178d3b005237fc02080311c7a01bc2ed917b013500c60178d3b000e38c42158e450c9203b4029402f805e38940038e310026381c01980371b6a064402c88a7006100de0178e250026381c8ad805680670fd4017c0131c0e01640038e31005e00a46ff803700661dcc3bc8f270e762b040438e4b0306063c0c58db51bba04047a88e5d0b4e0a8a01bc0071c6200bc0098e070862111c71e8e4b101a453c01b8ddc8067004c7038059000e38c401787b9006500de70b87451b3100ce0098e07006639543208e590c0a385a019c0071c6200bc2d1915d0d6900a601b8013800e38c4009824f0492093469d8dff1c4a00bc0148431088e38f4725880d229e37746cc818b235606dc39a4029805236d40038e31002609246ff85ab049e34ec017824d1c4a385c0f780391c7a016c4288d8100661cd47ad879d008e3954722864107e100ce0038e31005e45c45648032808f001c7188013049237fc70b824f1a7600bc4cc4039800e38c4009824f1a7600bc1268e251c2e09246ff80390e6a1cdc7938f5b0f161e748a68e551cba1b1c3208e611cb20f6402780131c2e09246ff824f1a763914030829d058100e60038e310026093c69d802f22e214d2014c0071c62004c1278d3b005e093471282491bfe063c0aa876d0e7646ac6cc857d08620192009c06700ba34ec0038e31002636d401c8e17009a366401487bf0e7a46aa014ce170052265402e8d3b009a366402a8067002636d40038e31181a168c88b8e4b0d9a3974204899715b211842188dff1b0238f4023807b10c90136033805d1a76001c71880131b6a00e42ee8b4d229e0c2c71e843100b6020c39a87391e4e1e844cb8e5d00ce017469d804d1c4a1b1c1a08e6080533914014805d01f1019e02e8d3b002636d40c781851c4a3dec6ee405d802636d460685b11bfe01746c080671b3201a470b8d991b0239140038e3108ba02742d582790fcd01a60038e310072193c72a846104fe385c67580690e8638f43fd909b20a63962034c27f000e38c423080390f7633ac21687431c961db436681ff1cb9019e02e8d81000e38c460685b11bfe16ac03680131b6a0a8470b8e59119a39148a7864f1c7a3954230883920a610b43fd8e4b0f7a1b342048e5c80bb03bc0748d99007a01b472280691166377402e80071c6230342d88dff0b561774626830b00da004c6da8419085601cc72582af00ce026a039c4d30311019e60685b11bfe004c6da81b500ce02c2034c03d000e38c460685b11bfe1774626806d002636d47bd8e25235a38f42158073034e01a2039c03d013501a688d8e4a80cf001c718842b050101860038e31034a395432088f91cb1014e0298d988027018469d80071c62004c26690871c7a10c44e44061802613340f487b71c9615c4269404f800e38c43278e17169e3952026c0071c621b643678e4b13363972018c6cf1cb9004e009803101f200c46cc806701f900c60098d3b000e38c460680730542018470b8e591bfe00a4722914f0c9e38f472a843100b617345a78fa3083900a61508e5908fa03f2009c57103d2392c0038e3101fa106421684f9138d001e6068013009a001c69d80291c7a00c472890692196392c77d8e5d009e381c2ee85b109320b7c036824f047e31346ff8e451c4a026c2b88bbf0a660b6c21984d314b1013e70b8029002600c472890691c96001c69d804f0ae2134c27c8ddd000a37fc8ad88571c49013e0188e51000e34ec016c25500ad00a60038d3b0fca00c47284007806239440278ddd000e455471e4007802600c4728802d1bfe456c7128c0d009a013c6ee88671c0e04048348e4b032a07b4607843b00d236640388511000e3604052802901121f0439984cd0fc640c4185818103ba3f8c8b54069805a37fc0188e51181a004c026804f1bba219c70390691c9610ec8ad8e25032a385c44691a10ef1013e00980311ca241a4725802d1bfe456c712819500fe05240dc804f1c7a13e4269858f1c0e092446b404f802600c47289069005a37fc8ad807f029206e47258e25032a16bc0268f5722ae432477d8415002e381c72e84a9067e0b5c4618ee5027900b60188e51005a38f48ab8036805b004c0188e5120d2392c21d805b005a013c6ee818d010e1cd43998f5b1f4242042e68e590ff2385a027c1111c0e004c0188e5120d2392c7bd8e25130a16a40168a9d05b6462a019cddd0a223662018c013009a3bec72e859b0062013c0198d3b00d237fc016914d1eb61fac04292031caa21bc72c80a91fd2022a054c43d01171f7c71e408580d237fc01880131df639740198d3b005a45347ad87eb0ed6201c16d84a9097a022c2288e4a80d3004c77d8031066a17b48b584bd0dc100ce0278013009a01b40198dff0b7a45ac123821b0266026a019c0691c96013c01880131df639742cd808500263bec72e82db229a07e40198d81208e1d0470b40859eb61fac40b80fc80d3004c77d8e5d0062166c02684bd1f0e45ac9018e1708b237fc72a827b05b607e43b48f5b0fee1fac5d38614809f381c009804f097a45ac02bc1111bfd013e01883350bda004c77d86e08063004c77d8e5d0b3638940278dff03da45ac01884a9097a09441228e4b1c2e34ec703845100b20a7c7bc87e90fde1fc472c87e31e9a1cec83f887f1b32))) (q (q (ReplayFast.packedGroup 6 0x3dba1c0c26b01110db61d091de86b3044c08a8a66868b0f440df8625074a09a4570912b16962df40668059174a0fda12ac2550cb90d0e8c38f87038d0d0619e89ac86370edc18d40cf819e300a19fc53f155d0cc63038f6c86530cec59a43259616438a0aac54112a1027e1e68155013e418a191c62f09221f2218fc04d0cb90c3e15e801e861b1244177cf8d01aa18bc40042dba0de3e3a083c10705b50b7e1da839711020af477442dd8e1e413a16dc07702f90b6602c82b685870ecc15e91431f190b06164834719490afe13483cb1e1630fc5a58b7d0472017215dc71914910abe058840d1bed0a862f282a08427084c5e142ab8402486a151c68306890a86798842900ea15da14fc6dd0c022044018429d81161b743008f4300610a5603086fa8527148c1b08afb18321a0c2de86df0dca018431686070c62187c3e1428d8d421a5c018428584de0222141c3511fb10a061128ef284ff025c1558091004909ee04481de84f3154402981e6821f0f540874229839248dc1ba8373017a02cc11441f9a45e0314065811d03f1097e0959129244a02d40b2808d0365093612692470252047411242598c5e364a12bc551093a06f40f08ef309de014c1c1907c84a70ea48f5424da48a0dcc77142498d3a1c32122c4a502d6048c860423d8c6a035a11ac15902c602d2114c91f044a021c0ef41f983960dcc11281df09de05740fc8086844b03741124227a492085c112c0d90049088e1e8806903bd088610b83cd03be3bcc0b4852b016a0624102421781ba48d2102c047038d07fe1e087d30ec620ca0fcc52b031107ae06e81ea83ef1c0c1ef41f184ce0a9a0f7c3bb0d7a1e6c26b41ed88a600c20f5c0d9008e48ba0eec04f004a103426241c38936031491787132482125a0dbcffb09ea1a847f241afa04e21845988f82834f1c4c0d2c54d0acd06862a891ec832b0814301826283270ed413383970d5506461e5822b056617441c283351949063e1008c48831b0f2c9194189816a43940534185823a02d20b7c59b16e505562a6808903c505460af92490362036406e804e82633ddc098413d81c20ad2098cb250b4205ea017c24711310046008802e8053004401440038022000a08dc011107904460088884821f00442f741018022144207fc0110bed03f600884aa81cf00442f340e580221662071c01109d102e600881c2816b00445e240b180222f22056c011094d02ae00884a08153004420f408b8022101a044c01102dd021e0088404810b00441ff408380220fe2039c01107e501a600883e680cf00441b6406580220d62031c01106450186008831e80bf0044187405d80220b6202dc01105750166008829280af004414640558022097a029c0110479013e0088130809b004411a40478022088a01dc011016900ce0088220806300440f5402580220092010c2850431007e31783fa8033126c07c401183e200440f687ed003e006442c872704b2008401990268043155c01885611135007e42c803b1169006642c80110032181c0f881ed0fda164c2c381ef04ba03bc24c862710e607b413e40198022008402381f103da1fb42c985870032007c34987070cba039c07b80c50c4d011e30388588043216439386b7082e0d9c1af83550062226c45c8895107e224c416839509ed004641a88590dee004401086b706be04f4449871f03da21640f7860704ba36a46d28da71b66167c2e485f10fd61fa47ad87e3230627846bc80e91b1900ee20b86b680730e9c87740379f1e3bbc1f14035872a1e8a018c031116900ce00c80210649006e2a68495003500c63a5889a805f101c1118cbe8057196c305865c80530394071802502de4112009c607000f0984020825a800b004c72880071c6200a42178e3d005616743f980131ca2001c7188029089234ec2178e3d000a37fc70b8041005e426c03784451c9600c42718ddd00c6381c2f482471fca18ac431809b177e02e48844031802639440038e310052112469d842f216a38f2002c029000e38c40098e51088239142248d3b01de360470b80131ca2001c7188029089234ec2178e3d213639642ce8004805f004c72880071c6200a42248d3b088239142178e3d2136396403784451c9616740d780ef1c2e36048e18dff000b44ec00282790ed2381c3c585e911163f946cc4029805234ec0038e310026394419880071c62004c728859d1fd217d471e802b802639442e4802a805300c40148e0700da00cc0d58db51c2e00bc71e80131ca2001c7188b030fd63c9c4cb8e5d0da21b2471291971cc100ce0178e3d0052381c1238dff002639440038e310076167458187eb1e4e457a018c0131ca200bc71e85c70052381c0038e311c9600c4123824b1bfe389488d8b031b6a1fac3f483291f4222aa018ce4b002639440178e3d0b8e001c71889030ae20a546da402f805200aa016c2cf245900a60148e55002639440038e310b3a385c0168e3d0fa239642b580131ca217240038e310b3a29543f48d1113123602016ce17002639442e480071c6200c46cc802d005d00c60038e31002639442ce805f1ef20892017cd811a221bf2016c0131ca2001c71880ef01d2391470b8a311b3100a60038e31002639442e4859d0be61fac79380351b021fa44c48e16802700a400989c88053004c0178d3b000e38c40148e4b085a) (ReplayFast.packedGroup 6 0x454497811712910456089811514bd17567cd81468b3b051c05c85570a6b1c1c29a43a38a1217520a3c53f156602e429f8aaf0a12438c4a5814712f20e8c54687030b3a29943098a790bab27740a785d48b3b1c0c05c853f155e21dc0318a788747252c8718b0b0745051e05c853f155e14240a6884107821d640a387ab0d1e29e43098a65085a2a341d1c715209e14fc53280b9155e0e8c4bc88410eba1e5c1dd859c8bdf09bc01245ed867a0e541ed45e7867615da2f2ceef0aef0e5c1d887848ac73fc40d485630eed14d616483cf0d3e2ef41a587210c6218d429a44d9816a072a110c14f0d1e1362031c217044203640318205008e0dd405e80b5011247d2180c0550db900a61d281bf079a0d2c16492091e220c045e5820f05d6015401443a994220f8451f40338752030c01943278aa61a2c31c80e1027a0c9c2bb43f18e0e18e41f88bbd17c50c6e0a7831a86b30d644998117129914d614e81d38a4e074a0e6c70f237100ce81390db114a00cc0e6445f8dce0f4c5d28269074a21748fb80db000600ec7ee845e87031c1c66f43478a6a1d9a118c0c3068e08047898bcd04d602a4047823124150a161c28377060500a61c08aec80270d541158013005220541428f9c8bbb1a242b745d58d1e1f3a2e4c283127912be2848fb4878b0384195c3cd0656077a1c7c0e1065b1bc42fe432b842e08840b480b51e0e03c401f81c686272d2c02c41d38dc60cb419586070bf62e7205cc53f03a623fa032c065071e02e20e9c53f03a617540e983230626074c29f83c5171a179424485dc87eb0cf42e4431383a6252c2f3816d8d4a0f2c0de83a70696038c1648c9107ea12bc189803102da01cc66d8e15004a0c0413782ea8bcf14fc1e281d312962acc5c68a65085a1eac4bc802d21c5169e1378377039a169c06f80468bcb074c5c6832303a6252c1e2853f00ba17741ca8a650272437a2eeca7912f213dc55945db875e0ecc4b545d987660ca22eac70124720f142e6c7031565172619d8a46878b14fc1e28a8c8b8f0ecc1cb8328878b074c1e287151e56252a1d0c3a11429170e28c86e48b83081c13145b7826e16dc2d345bd8aae13c21d0c70313f50a2e31b8d04847701fc07a421b84760ad202ec3cb037a0ea413480c3115201943f6828b0742073402e804b10e2086a2ddc1370b6f04942d8c0db01be00922d5c22b215a20522d3c3cb056a493411b8046805b0f2c3ac881b17aa1df41bb826f046e011c01681cc8b4b25c4381898281730d2c05c45a38a26251a2d0c0f701f200f4068459f81a6050a2ced1dd14f1166604a825c8b27143c5b6458f8eb63e322bcc5790cb9161e2a089128afb0efc47641d383a614fc38a8fcf139915e650484b28aeb2aac289890885130a2432b45738c462cf22b8c4011c59158e2f18b9c89130e5c50340218b6e0082225c49109110be6311844a85d70be417542938e0e0a4a1ddc3bb0ac5129e1ca84a6847b1c1c11e428784d22052125c24b050d15be1e5867681c70f2c071456d87aa18622b5c3b30ca512fe0cf84be8ac7053c35e40b9874a02e22b0c3b1075e287229ac3b1076a0ecc4b241d38a6a074c29dc493153d13ee19d84fa8a6b12440e9c1d321f21c0c1ff845121c514ce19e83950f090c361868a9a83a7074c255452f867a0e546c944f98a8214fc49341d383a613e429f910708332f04559402d805a02d20e9c4ab0a5e153c34e90e3093a1a9c28c814909e6106406a81d28a5f13e4883451591e63e3c53845118e0e1aba27cd0f90a221c0c1ff84f90a2343e429f82491472144450382df156514468de894a87c30ec415e83e089f70e6479744f98e022dc227ac115149d014e02981e289d30e5c2fc44e3807e03ca26fc03b01ed095e2a88257017a13ba269c03f01e109162a8824509a602f4059822500a60782269c551048a134c26ec22509dd134e1d381350399133e64886810061132e88c84a71fe9042e1c2810b03f90e1e8c08386897b467c13044bb80d601bc8f6402d82da00b225cc25d0e523cea146c6e3051a1b9225bc53f11fd12ce32d802b0c7d0a362dd828c85170a442db828a895f08dc0ba905e895714fc51c44a7873a250a251c60706ce40ba250c70307fd125e228894e8907035435c447f8cb619642fd805c88d707ec820433186be0cc2234c26d0c351026342840888cf127427980792025118e2a0894288c315044aa44518a3212742a7869d0d4e1c1c2d08f0d09e5033620680cd08f511363a78607109906de0b08551036d112e3018656888f03347e288a2888b1114223842f0995111e71c84491a6111167148e2f087a34ba052c60d014a115a21dc17502da009221cc2011dd5059e299901502cd07de1da87db0fc221ec39781f6886728648fc8baa885b0ed42ec41a18a32068220fc6b30d7e0c0a175c00905d510766b387f5106e3a72108c211051d105e34385fb0db5102620584c2880f128c3354405872a158a1ffc53f15650ff629e8a6887f712743d243238c722d9a0a1c3bf0645040e00b800b0285007600e810322ed0fe631483fa820f041c158406180c244021fbc66702120ff21fac34b225d0fce7f68daa87e318f431c83d30c0e1c1c58786f90d2a01721b7c3cb06dd0246116809120590fbe30383671fbd09fe301827f24bd0f9e300865487c71c4c65843a18dd2)) (q (ReplayFast.packedGroup 6 0xcc3e684f880671854019814711c9185630a80b884270f542a982128d5702fc2a080391251042616581270212131a243c2bd1fcd02fe05f855307aa084c085c10b017200ce7cd80331295042e24387010932042c03344878aa60f543558213a1b6409c63880d9090e021c033836104251aae32b80a901723e6c01986a58a82231a32bc49900ce1c1c085c6010c42197205fc657017e042c3e6894a8217031c1d2862502151a660d78908817f195c05f8697835e12da05fc0c70c4a126460880bf01ee03ec06e809a8d27126486e4685918e19be1d38b0b21de438a32bc3d70cae1c0c1d082bd0cde19dc87184991556124c708467786c22bec60c85231dfe02643e146158a3e1852337c703121206bc2a0803912a9195e32b87cd0cbd199e2a089248c2b185409786668cd7124c55546678c2a058404981b28caf197c1d390ef035e195c0d782df1211197e2a0892505be255232bc53f11bd194e34c8f428c9b1c0c53746478a8224da31ec3fb129d187e3418cbe8c33186430ec53d1475186658585bf8a8224a2067c201019d134e29e8ab888f716fc27444798932031c31288a2808b3fb402284d2814706fc37383d51f22203c86d80a3204d034607c80f1093203420d8c499018a03da025c09902be06c408e8129044d00760098355079a06fc04c8efd02be486c29681b10096089c10e85810039102e02681ec87d70ef48f043c789320d543038cb100be1b721c7c7070d3e2ef436e86310c6a022a148c499018a48f2057c0af0dc10a3e1e3871505060fac1bb838e84e703f409080b084db126486c426b9fde11e212bc1eb04ad07b623d8477081607b2106c27307560e42051c0a312f902fe05f8b2882370dfc136811a82170a3c148820d06fe09ac04381e303be14a406e8487021518569239129044918360d880991de115861cd82670ac117e68bc85f88c0b0d447a445f981a2013c5fb45f781b64932090c2cf024247d22facf8f0f220b922eac4990ba917ce15e89a08b570f043ac881b1e0a3c240698149248630542d545d5879a085c0ef85d501ed176e08985db033117c67f7910901e1179604c8f0084f70f3413d45db8e621d422eac1690161103e207803088f3230c91084788b970cf478785ec8b570f2c2d5459da0b20cca0dbc1b7248d15e604c860724bd15b637983de8ac318bc3d3415181320d4c0a8454b8bca3e32257c269095d152609481c68a2f0ed43d94515823e06c226fc523246e04b411a81b4895f17f45dd83d101c2055c0ae838f007612ba260c08d004912be04c80f0890f047c0978024890b1b1473a441f84ce0af477b41f18c5e03540f8436d9f4a1eac3bf873f0ad90aee31c87210d362d62156c48f0909014e2a88052823305ac26f401f920e007c08c871923ce474c1b690231f9e1474362800511b623bc34789048233007c483811905761c647e788d50a8e22f208cc7190936479c81186c50db2172c2bc401f920e007c08c82ad11f5103e1e5822b06aa01547fe43e39eb2233a156c8d9237a231c8e388cb0c9a2424389849b05f2181c256802b095e0164477848704d20e9478982ad17690afe1d282be8233046447f42f98c02188c32e411991f6241c00f88d9237a126c17c84c109360f8c30e8623095a1c4c8de88c7119612bc2a6841f239223a447e840f1202050408c44c187c6187431184ad0e26231c25788ef083e121e47483370956241428b8486895f181c389835500aa1b8c29084878a8a240217cc49b07c6188c17c890900ce232a17cc71305f1107e303835f176a31142bd42f99212152c472849b1f1a03543af872d11fa123c29c8483090e18a420d82f90cb2241430e80e6803f241c00f841f11fd0fd61fa8420881f103c7aa865c89570b1c36a4489874e43fc09184d8883f126c38985670a92241447e848f083638d42608351083d007e483849b034e241c47d88e111ca232c15e9215003e2422201c3b1066e0b1c201857683270af419b82c7032511767c683370bc9046608c889c88b72c6c90842d3857a00d2156c269045a0ab4169803a883f3d247f290f687eb13041a843c99aae22b4337439f918223d408c88e686a3178440543259d22360c22e8e9a853b24140e9c90918c223ba0d7c29d03a602a438081471f2202e42a983d50dce06ba0e9c53f1296074c1928a6483e7180401841d38a7e02a40f98979053a29e405c8aaf03a61d643d5875d0f2e14244a58701028e213c37783390d1204343908253151a28e42bb8a06853b02e429f80a903e62abc38081470aae30f429a8ff10d3e25e453286390c6a18c42f8875d0eaa0d442578117155a1c0414e835513990d4619e8a8c83e7051c5b0894a83a745d428a41cd8d3e0d447f883c90c6a18e431891df053a0dd40e940a987ea07340a3853f01720e7c4a583a7091200ce1d386e707aa154c019902718e2436c59888a503e6116c05480a31f22107c5924489955e142487c85db14f20cec4bc83290b2e122408691ea873f0fd41cf814687eb051c2ce8553129646f458481cd028e14fc16e8a8d07ea3fcc2b083df09561eb45328a7911da281a2cec1cd017205ec0a3853f155e29942f9859d0baa43e22f9c14f029a25aa2eac673220d16763858dde839b17542ce81cc8be345d45148832839b14fc05c81cd155e441c87c867314c907360e68146822b) (ReplayFast.packedGroup 6 0x204189832d05ae0204020845910961a0c1e881bf00ee0d2c1af80e1161605c424c813b0042049c16581e70b9a14a4296821b02fa131c058840905d20bc41c48f410d860fa423880f51b1e0b9c04e417d8dae1b1436c865d0cfa0132093c1bf07a21a0c1af834b01c205c409d849900422c2c3788b31221e0bdc06840b189863b741e4847280ef0b5c04080410d061204184857301c20fd403b82cb0162023c116807c80ef0384145860700261a0c1e88b31020e1034158807702fa049c5858309060a091c068440d8d060ddc2c183031e820bdc40c82608793127c02642f39aae0f24456888316250b9e24984ce80430b9c17980210f8612c4264413b881a04ec4528edf0991027626785390a0e367c7658ecd0cea361c04e859b0fcd14e62a0891a899f14e44e340b1816200920b8c519099e05c22b9c68307a206fc2a885190212000403485731ec90fa635f83e88b8318ac07a404180820cb605484b6859b08bc2ff82608183149c36d404185ae02041e885571096038424c80410026181c1af828b0b8205c429380c10dca1b8413a86b1082a0b342f78b9f0c860cb22f7c5c100720ddc1818f930bf90306340867b071201645cf40418072126416b808101c20d141e885ef01820d2c3068c51070a0ddc02091230bf90306060809b027e44c465440c18932030407b460d8d0219ec36586cf00b2196a2f7c2d70102179e070849901f10bee1c28377170217bc5b787c30bcd0bb633d82fb05d914e64da89cb0746234a196d0211de50c1e366830484f30f44196404180820c1a0b8c0e107a232ec0b8816b04f202c605885388b8302542e045ef9e223422176c2ed07c9179e81081e686270f440df826915c20e941898ba08b9b17bc679421b8c6e086a2c1c3850d0a0e22237c0f908de03c2083c385020d15ce22a82788a7309bc85844cf893a3c0a13ac5830afe1ac2040d1cf0102033c0cccb0b0d49033e29e89008103046c2668535006606bc22c80cf0e021ae4381819909522c2c34184cf04ea18943c48539029a02040bd856308c102066ed80811bad14e60cc81af0d0618943c4895a899f00cc29a811b019e1ae40cc8b0b0e06133c230811b0a6a0ec441987590f56155c1b285410a71133e2ab84cd0b4a0d940bd896f029e0cec6e5835f12b506663818509099a155c0cc814d099e15cc4aa8545157115ce1b2817b0a4e374a29cc9250bce24f2267c1990e06142487f810d0b2e0cec2ab853d15720d9453e4199835e14242ab85a512f60d944b7814f0676066425dc5451225066687f8ee5021a257c0cc87570aed11a629386de819f06bc35c83b1097620cc3ac87ab07c212040678b0b0cce08043fe40cf88d2033c4a744bb8b3e2c2c2c34469877a20cc3ac87ab0a7a45141f08a0c87d71d641f544198126130208dd1cf02350ea632c865b052b17ec026411b8a7e046c557811b0a6a00cc29f80b90a3e133c54685cd12f202e428f84cf0831046e29a85570976046c54b82950e062af47c687590f5605543e68ee5120a0d9450885e715010a5654b849917823e3455e87590e0e1eac1d48625018e18342b98469240e0a520fec53d1569046e25d853503fa186430f87030e021184267811b0a3214e230fc61908c512f630384bc82370e948f180c70ae6046a25ec4bd0cb5186609c86a70d6e1c0c38084d30a73035c3148783046b14f450641fd8a7218f429c86190a6a00cc30f86830a3208d478d810903fa197a30fc94f0a7304e425d85350a72187a35ecbc112111a9e09c80be8c3f14f45e08ab88a7304e438380d70c5214f429c84931545186635b84628c1b0dfc1b991e2897700cc4bf80330c1a04e42c341fd874a18948f180c703fa126490384bb01f51836019859e899f3244383869d047a035c31884cf0062180436d40bf893202fa2cfc53d12f508d62a7869d0d4e127428c861f08ce13cc79c8f5713a504ae16483a70256489411a860c84bf147c12f45358c32286a1b2c7070d5e14d21add1e91455029681381570aa60f5463890db0dce06fc3858f8b06ca3df405580a518c90c7e3878553101e0fb424c886d0c6a1c3c7c586c3063d043e24c810e84a3167c9234213893211e43fe825123fd049603181eb024a077c62c80f28217106c75c400784b6001c85540338066042c529821306c626c2109c10b00663f64529410b86b6084c085835a8d0b08247c4435b8d0a00cc2a0835b0f9a250a342c0330a820d6c34281470072250a35cc541054a250a35bc13922890a9629e8b0b152500a6341802880670a940198a1a821f0314917810f09f300fc07d42a5806613e41528b99170e1ae2359c3ab01450ab681390db01b2021c049815707aa154c63880b10dfd0a96019864d0d6613e401985410d6e29bc440862f10461cb415291bd125e24cc156892c854b2204411872d0f0218bc15289eb13de0ab44f442a587620af413382a5043e1ae65cb89b08d6f093492389390b3e24ba359c0330c9a00cc27c86b30d6b1264063923d08f10abe06e80d9123e013c15782248d6729bc16f89f089f300cc27c86ab8a7e299227cc65709f1185629386e489f300cc27c814711d113e6019864d0a8200cc53782df1102209c397861507ae14f427c89371dca018c7fa8c2d13cd185645f8ee511b913e64988ee513d902fe063862522ce1ff2019c0bf0d56)))) (q (q (q (ReplayFast.packedGroup 6 0x25545e08928828b012c2a0800d1216243416f891480971504025414389262f1a025c94f0012050c24c852309960514025895102ce255449b893d02a3101419b87ab012e17420a2c14502aa25540b3893d03ee20ec7564145899a0fd4756810b8926042a0a1c00d0b0d04ce2a28a0c824f1a2410f885e823f0f3c1994105a436181c14440a5828a0704082409d858e0cdc63640938a4604b47fc84c50cfe35b2025c507128d0036006902721b6036404380930096013c1148009013a0294051409d855a0032027c51b028500360258523023e02744fc804f013a057c0258523023e00348f48a72801b012c291811f001a0b7c512400d801a012a08fcbbb023d0276027815102be02742a0804b0452248c5c68127033102762a08151009608a4099804f02a2057c0b7830b00960cdc04e847b033308a4494416f809608a40048033171a24cc2a38a6082a3012c114866702be277440f8151052e00cc16383b720a1057e025804f02be151c559415f845225520a8c15f02a205bc4ee88270e5e10141ad416f8616013c025809d0065057e025852302be05bc513811f86ae047a0b7c04b009e00361e88b090bfa03845dd800c82bf290c0a8c30b009e012c04ec3d1161217f4070800d8312015c294815d02ae148c07c80f10bf200342fb85cd0c6e18cc325864906ce014604586e4809f0024025809d1dfa492410b815f02a214ac06c8273024209ac012804f0126014204ec1f90096148c04e803302de47a424c81bb03322a6c54b81b514e506660cc8abd1502064c50841bba48a491c1be82ae833311840cc82df13f104ce0998942836b15844fd416f8a4602740fc85be828712740db409d961217f404e852902ba055c0ee404b836a253c025853d1732050c51d8a0d07360b740b741b58a7a0024534416f941a2a4c53e8337057a1c1c1b641439096012e025853d23d22a4a025c94f0096062401981f9049a0e548c6853d036a283c4f18a0b140a27dc440868f02860b1c19b816f10420a6485b41b5849a2ad40258189006606d453e82bd072a05bc55c41b5a31a28f450f89dd0d1e0b1c19b88210f2e267418c81a3843e2e5a025c189042e0f341ab804b0f1a0dd416784d883132c242fe80e10a5605740ab80b503121524012419f909600ca08fc3cd023d06664ee8ee708090606049822482fb0af40b7c3370a2d04ce4508950824f2484128892281470eac38380a2823f057c2f281b90f1a024c1678226821315f45394091850a047a013c64b0bed002601382d7001200cc01087cd0b0d016e2838974804f0b5c01087cd05ae002429a83bd00420d8408d8541129e199c09986830a46209475680270122118c1f087ab112e016a048c70b054605bc4aa405b81324972004c2d70042049c4128c190412148c3418361026600241fd8091036a18b408484c70302127c02d416f98c224f2097c96f130627744bf412b8e0e48c2093c66f129d03061a4812a814f0f4c31c8707243a2f9c15d4097a02a10fa038ca090ca901a60388e0280af17f40ae8157177603841e8809301321732004c2d700421f341e882d700420d840048057014e06d40ab80c1012e021c034826f023f301c15882d9048e19ec18240a7823e04bc0cf822280af0b5c0108523129d002616b802107a20d840df80c1001206ec0dc812f010e09bc17592188013030416b802106c200241ae80a70346108c02b8e5f1c4e34f46db8e3f0c0e05bc72940578346301c02b40a78a2a088a02bc35d06c20f440ab81a300d20a140538ef280130b5c01080c106c21a0433d80090d9a252c02b82cd0099030616b8021104a253a004c6830d020f440df86c7059a098c00482ec814f0b642948d608043020405380e300421d8422f80b08043029c16b808100ca029c16b808108be008413483a523c602e406080e3835e049c2ab80a701c60b5c040826907e2189421c84f0824f038c38080a705ae47bc04040e38152029c16b808104d2189421c8480814f029c34b40c1853a232a02dc05905920d2c071805b009a0e248a540a7814e066405380ce816f030454940a7814e1c0416b8081024e2c2c05b817d0e06134a0bec2d701021d84152412785ae02043b080a70e0205c405bc3d30c721c845b5869b009a18ec1f38060814f02dc0be8541024e0b5c040855703ce0864585853d15720d94053421b950a0c8c540421987664464194893d243a25520f3c17d016e049c16b808103ce2c2c05382c10901079e2a0911909ee24f4160891c82fb049c152812708c502de01080b71616167a05bc0210b0d029e29e9145141a171c53e409d84de036c22a80b7014d01064a88b071279008616b8081004201043b0884b068a015203bca890e062aaa020c02100820b5c040884b0ec21504585813a8083008416b80810ec2010404e4055835e02c2020c2d701020084380855709322e340be805506be010202ac2d7010200843808b8d0072126407083d10aae01541a5807718a2179a03bc5570e02038401c8499171a01541a5817d109617f44528f9300ee443a02ac17d10960f4417d82b70c66079c234805f00aa180432e41e799e6002c09f8077060905f6340867b00b20ea20b8c541027725543818942824f0b5c3b0808081831c0c55c40b19112242204ec1af1112212c34c4077a23e086413a80c08083181c30a402185ae) (ReplayFast.packedGroup 6 0x9438090e30392148c096809306e6161429486110c52256c4d18b511399049611490e2804b04940128055024e032638087210d12066490e811b11de232c06480210d55049e38080250c7248c429581270a52024c8714159899a155c29388f7119623ac47881530b19049e062849910d2032c23a92030cb1049601287011492066487c4093812648da012c025024a1c0452484cd0aae02c41fa807708362d7c70d836702fd00960928701149202c40128701149243e2092c125024e05163808a4901c6294a093c2d7024a02bc02a87011492169454d88410eba1e5c1dd8218824b038c32680af018a01543808a49067a1c0c05785090e02155c2d2814d22ea12643af875d0e5a1d540cd817f00fe181c07a865b1556034c3148493091501563808a490312212c0518054813b049c04e8041024a038c0fb89670a8224dc5b08a5322ea1d643d58707033207e429a83e113e1049e04e804101c607dc09382e314a60274020812501c614244b38a6f029a45d4646875d0eb21cac3ed84d708fa20c2093c09d0082038c3234125808200cc42581f7008200cc0ac8009013a00cc53783a31496004c4d840f3a1de0dcc91780c50249010616b809d03ee12640798041018a2d840878707033207e40938a2b12e227ec1de8f8d228a1d6c0d881dc824f19cc4b1895f0b3e100c0d8896e8083133407982d7013a07dc0ca8557024e1504489867312861c3c0cc81cd03f224a449e8041124a0ef40b7412781e607dc18f80f30a820b5c0fb8943024e24a43838f9b03f224f42018924824f154c31c83270d1604f4093893c81e702740fb814505c603cc05181d303ee051407982e305ae02741d181eb043329cc10689c083d702741d181f7028a03cc05182d70ce625bc106848081e707dc0a282e3013a03cc0e980f303ee051417181eb14562f044b841eb813a03cc19e83950ce6364c317896281e707dc0a282e3018a02742848499245e43bc086839304322a6c521833d0762171429e807f157207ac0794219828a07dc171809d0a1212641d1821114e6018c8a2421183ee43bc1c9922f021a3b94062833d076a171403f80f303d6187416f8234828b02742a08145128625541d185c8828b02742a08955085a1ec43c981451061074e54d86731305027604e819503ee0b8c35241b39fb60a3a04ec195004223a40ca809d11f506c63838bbd07021a7c4438631240e022c878804c813b06c438381f7033202740ca802103f2232c47282c311c106c604e81b103ee06cc0ca80211196074c46c820d9012181c115835504b6001c461887c8367065446586bd11c906c60ca86a482b303841e88499174209a406387fd02b20a1c31b85c1056105f659882d5041902760fb8499013a043c0be80a381c206c204ec19503ee1334051884b01c217f42ea809c814707dc1088195004212640d980a28423065448482110427065447d42118422084c16f8217832a2392109c19511c108460ca802103ee126426680c70c4a111c07b92070ede08940f18169013b052404e417d83ee0654772922f018a242447088fb11ca05f420f806301a628bc271827a8413031c3128213221907e624c80c70c4a1ff423c825501f507de0ca832c836f065446541b38e0e0be4033417d82fa242204ec8ef121223ec04e890482fb238447788fb072e05f20c0c3cb14f9029631280a50e0e32c20b0c4910a750296063862508f211dc29887a4809f147c0db9247009e12940c0404f8a3e06dc92292470aa2013c0b08531094a0dcc1bf80dd014a00ec84f41958a8206520b0c1610365065600691bd0329079e80a84448377019c86d902701ba03643118157010e00ec1084195801a247404c82ab172e0fbc1b381950c0e1ad480a8413088a251a0acc6250ffa0564063912a8217141c08541af87660f6a0d1c39503ed056623c826c828f2eec1e2412f876606ea060c8790181046e0c181ae803f12dc00f40e38306038a040c2d70101008616b802082030b5c08d40af8306051a054c183015102361bb8bd480b748f408090dc8097219c057400da3d214fc006808d1519003629f800d011a281a006c00d011a012c0d1812d1432071c0248432801b14fc0468aaf0096068c0468009001a079c5328a39080629e2006c00d025e068c25486ed011a002438387210d1229940648158801b00344bf800d025e068c291870700b639320fbc3af07b904be0d1804b03920dcc1cb800903ce04bc0fb8abd14d62a0420281930f56099451f41f7825e012c0f3808d0a7e0ffc6308a78825f012c0068009025d068e04690e2825f079c4c1897f12ce04bc4b78821058e0cdc347879721d6068c4ad41e786ae137a046c04b011a0a444e041dda0a20b1c5394025a1de0ddc917811d019603142d88024811b012c43481dd046a0ecc8778377245e047406580c509320a440e080d30b62075c3ac87ab07c2268a012d0b1004a023407841dd801a012c148895a838342c426080f283770f041de8a2c836b0264853415995662ab40888a78824305640904191a45218a40c841998e0e126431c87210d2a0ea2082c1052479012e2a0804a82df0b1c833404b8096250a0afc8c32435018631c852302561c1c29480610c02496432a404b9296253c02584990a82251c29184510e0e057c283815482bf3b3c0a2c4931d59012e2a081450096)) (q (ReplayFast.packedGroup 6 0x7dc04e81cd0932066400e4009801622c40044055801622c4006404f879e2ef42b181a916d618c43038b5d03f5013611986a3065d00961aa83008017046c005401d83f2047c4ea400b803a1c0c005804d004a1c04052804f017202c424c8021021615643038cb10cb600ac31080850c6e103c10d80550db6146405b85930a821694051895480ab0074381802500160134052804f01721264380855919621884303802b0cb618dc207821b00b202c4010810b0cf202dc2a2859312aa01542d2404f809a1c0401280a50a3e032402684a1003b007402740c9893215641b3921b0c0e00ac14640839eba0bca00ec00b009a009454b801d028a042c12f80b0803b0b5c0058055009a00943808a970b4a007405c80b1093215641068607196229cc32d8621010a164c02c80b70a3219e436d401d809a032a005c04d003a1c0c521804f003a0ec4026802502021c0407e800b017207e432680b107420cf415e85ed0f561ebc3ac875501063e342d240838aa2095c91790ef016e04341b9850f0d75007600e8701004a040407e800b017207e424c804d0ab2181c1aa8cb10cb6001c2f184b2803b0074027c04d02e100760268701004a040407e800b017207e4058810b14e60e8400e85a51f1e04243ad401d81fa002c05c80c50932095c0e38a2f21de0dcc27c80528017013400e87031486013400e870301921c04012810101fa002c02781f9089a147c2ac8b9706ce486c30380991e5a1b8c0418f5d0caa0bcc3148aa116a225da064d1bd0017013407e8701089a0094080851f0b7a2e5c1b3921b0c0e1b8c3728fd3001648ea00ec0fd004a0404026801d237a013c2d28701004a04040fc804d151a0c34515404fa48a0e0c027401d809a1c0407e844d14560094080810b07420324081801d0b4a04242c741038aae040a064c04d151a03240268a8d0742013407e824d0b4a147c0b38a2b01aa0ef40128101021604243ad87c703b2112c0a4862f036a270a07ec025009a029654b870315790136380804d004a48e40cc833e809b029401281010e02013429a80fd14d602e406b81f90c52294c3c189f0809b029401281010e02049405c8b710d3a08f428880d7057207e4314837d075a1144093804d012604bc3c18a250b2628ea097ca0d0b2627e2026c3950e02009408080b903f21264465895f12c625bc4bd82bd058e045c2e5866d080e0134658895a824f25c45398a930b2623ea092c0a5004a040438089050a7e2a5c19e8a3f155e07e450885770f561d647c6854112fe043c4a840a5804a040409285350e0203f453583bd01ae18a452980d51f1a2d443af8a650f02029424389f0824b049c24b8124825b12ec4bd4125825e0494012897f147e14fc55780a5025904be0938025152e11444a185451525049e09280250e02049c43490ef06e60ae40fe4127867e147c2a7869d024e06d40b089a30906256a096ca11057a04b454083f9177904b622e8a10824f0ae41b9815b02ca1362092c0250e022dc41568f9b101e3e4486d9027170e1a2431480d302922e5c54089bd0f522abc3cc872d0895047e1b186071962196c00385e3023d046e3808fcf090100962a0802480ef013408d402580ee3f6c012891c823f331400385ad043a002c79d411b8cb2197431881f282230e7c05f84f480eb3d2c8d9807503bd041686e919f0209042e3268a528193151c09d401d8aae1c0435a83ab09e21ad400e811e80ef01dc0128170817f044c08b893e80ef01dc01280bf039e008438084630766032408581f9022245d43ac87ab0a8224a449b8533124904460a18cb5012502fe03b80250e0204440408541122602fc4a541118e022f7c0cc811b119503f60198966817f07e4359408b8542203a03bc10b093200943808199014a02fc03b8357079e04445de83810d3e221c31885290a560a7c045816301fa11d423b804d16d6198c0af823e811745241688687009a16e4810407780ee02940cc83b301161d7439581250a823ab449e81530b9d049626685070a020a4c0964077833201dc2c340bf804a118a052c499014a02fa08fc49901321a4c1b384bc821700944a5408b960e075c06a8a2480ef00cc0dd82d70d6500960458025023e049417180b10a1212642668077021603cc2d2812f029a20cc3ae872b0b9d042654d81091455042e0458025023e020409282e3093213342ab852700ee133438081270215049604580af023e02c47ed88d8823f022c2ab91e90206047c381808b07fd047e8f4808b0197155c0658103852213c2065d1e921f1024e472878311c1022e0658093021e12640628025099a1c042ab811f0206024c3808025019602040fc810f093203140458124828723bc47288e905a62382092c081099a155c2938127024a042c096ca771402296c1698a34824b042c4ba41038196024c0878499018a009426687010aae040c08fcbbd07021a7c44381b10a56481c29384750c82013490186e30db619940058a9106aa08fc08f41038126126406287010206022e877837506e60ddc092861b01163e042054127884247642c5857f082d040e26685570196149c5b088f70126043c0bd80250102126438090ef245e0dcc08181251e62056408589691ba5032e0498499018a133438080cb052243bc917837306ee04740e0812520f6050c4e441258d3632b2049c697024a) (ReplayFast.packedGroup 6 0x26ba058c009134102be0048990815300244a040a3801224d204ec00913b1025e1d9833b029613dc7c7836b1a2d00760048a990152028c0048097151a2a6405485210039025e0048a99012e006c4b84097812e23ec00480b114e6027454d868f077202a454c8537015d02c6544841b00122a64054852509a223ec54d814d03fe13fc26b40af8a422a4a054c00924022a62052c05907120ada051c51d152d027600492151531025e004920d153100c637486eb0061024e1b9910a811b002455f4085820a2e5a02dc00900b648344a9808380122ffa02dc0090106148c9068ab10932016c4eb4041801229b402084ab1505020e22c920d0012148c4eb8009155202640da921b0c0e46cc041405b8b0a016c0da408180122602033c00914250156236918680a70024554404f801226fa020c0091fc100ce31c83d304560d4c0c686a905661ab4137827f071100b60048a6c8043002454c401d8a862a4a006c499018e18943b780f7088e0364029400b86e6078a004c00901020082004c5410016002449b400b8a82020400580090b46231a005c541003a00b4019800b00120034027804100aa0e8c0338b8d1225019e004800d0366244202ac009001a06cc487404f806600b400e800b032a002400684a700aa013c1d1833900ce02141e880e1197605242318d9310a618a430b40858012244a033c00912a10156004893c805b00cc00580090a8200b449e8f8f0eb21f6c41d8946809f002446340338a820a0c019404180160654004800d117602745c688c4806700240068033008205cc2c34041801600b400484a7003a00341e08041067a15b41aa891c808300242314033816200240aa402d8016065400486a4803b150405280098066038c0208085001200cc057800d0146010401980e312ce00cc00e80e30082013c7fa806700aa002c27b8a4b001a00cc046800b013a019c02080e314d600b452d87db10750236019804101c60ff2042c51314b5019e020803301c600245374041801200cc057800d014600cc02a8067085a1ec43c9800b008221244ba4067810a010602a839500660cf400480af001a002c1d9927b21d21eac06980bb0082031424c80f500ce1744036804710b60dcc0464067801200cc0058055067a0e5493d87b10f26060c2ba8009001619ac2ae4041801a00cc0058055067a0e5493d853d0f56206c2ec867300821744049818100cd024e1ca8a7b0322273a033c00b00aa00cc19e8395001202bc1d990e901a6031493d87ab0f621e4c3d78755001a2f541bb885b021a019c27f809680cf002c2ae819d091a08ea02ac01d00a9013e027803280ab002c0198009015e2a2428984930aba1f6c3ac800d014601544b88f8f14e501560068009006602bc02a80a312e216ac4e040558012007454d4033801a002c0ca803303ee028c4654033806602c4049800b032a00840fb800d00ce20247f988e9120a14640a8805480cf002c0ca80ce80ab236410688ee8067002c00e8212801b00cc2df8009001a02bc0c180550932032c019861c801b00342a0803312510036019800d00ce2392006c0a90066002c0068ee5146d02a647280338012032405780b900aa00cc16b800b015202dc04e82091102207c2a0866702aa15f4925893c816f0324054800905c602ba054c0c901720154019800b015202dc23140a980120324057818300aa02a400480c9015e060c05c80550066126407980d7104e1cbc216850c81e7015406480b90066002c10891448193032404086a481af002c44040cb84ae03ca064c055105e02e4005819503ee3b9447d82df11c102e600484610082002404980af03060154054c257093203ca049c00912120206005819480ab01544b1808100aa161a040c00b032a020402a89670152024c02a800b016e00744b840b78c5e14ba054c055001606da049c08500ab15040498929012602a429a800b001202dc1a387ab0f621d643c98a3500aa210a05bc01d145502c6005809c8153024c0058216812715040058bc10126029600489548127002c5e0801d077a002c0ca808100122a6c4848a6f072a0cf444740858012260a027c009009d019e00580b6809f3b94057404189a600260058009032a0082008c7070d3e013a004c011033e00444b38041001602740fb81950022002438381f91fea23a453585d90a22292a020c0110012294a008c00b008202a40cc800b008202a4383818300220b5c00486e700ce06fc1ea884504923e6c40790270c6207e40be4067812600440048041094e150403389510a22114404240938082060c00480b104921444228812680cf002c33989128083024c00580670492010448240678126002c00680671f36212c5c384a3002244e2049c0a5001606540fb804103321c1c16b81f901250296004800b0425004605c800b03ee01040878499018a02941ca80c9002206c44bf85d9150103261ca81fd0a22021205cc00b03ee1c1c16b81f9033201040878195014a024e4658093120a18a406b40b79e6e0032052c00b03ee02940088249016d004634e854f037a1b9c24e8f650a3213cc229845508ce004402385e1224a216a05bc0a5001606540048511024d02c6005800900822a5a052c0090016027454b4085801614f44bd85d914f901562498a351f1a25d200ec00b05c607da004c0550ab60024387800b0aae))) (q (q (ReplayFast.packedGroup 6 0x2c2c01c8a9f0a862a8a041c49b09590056210858b0b123d2c00a80170f3d01ee0a6814b136d013e027833d016d01de307846a80b317ec3518637047217aa025c04b01760e64051404b872a0e74054400d801a02e417e80592436081c1558607172e0d9c04c867700ee01ec2f4871b22f616140dc8429009501de029916b0889016600680b905fa486c3038b970132021424c8f5d03ce014a020c7cd095e015c070827901f203c41c2837704de126489e403b85f2016423f403581e6151c071400d819e00dc010833b006a0204006803b0192053c02080e300ee02343478083005a176c28580528107033c071833b0a8a032c341808f1a02022c410882707a21e5c39780831851023e067868f029e0cec31480530a16023c31780f4811f033c07082b5043e106c26d831c8117033c0a7833b1f9a34041628821104e1d543cb872f1852087c04180e105620ddc17e860706be0984181807f1941020e10f80f505fa15dc0454077819e03241ea8f91101e2f7c5c386350d1203d4041831b00ee00b2045cbb500cd01de2a380f309322dac03b408385fa0cec3cb87af0aee019c5da81f90205010606780c9029e008419d8041005a46f4033808300a6142c20d808b03de0232045c80f0116121473f408380420af407a80c900a6142c010833b10960fd4046868f0836001470d86c51c6d01060648183161600e406580f30a0a014c29384110ae100ee01a808100762e3407a8245005a033c01b802104920234020819300cd01068de803b81c600d404080cf171a010401d84a502d6023c5c680f5204e0234317855103c2020c7f286a10bc200146ec83151c09020e0d08082811f15441218f2d09f901062a880dd184900ee01a8081171a03d401b80210aa20034067833b0082089486d81e1011a18bc17e860700761f5432a8e2304963cb42378053213a047c69c403ba1b62e3407a808d0c5e0084067833b0aa23bcc047857700ce00ec08c86450125023e01080e3019e0ebc3d5881b0dea151434480cb093a146484c84f2808300d40408b8d01ea00dc010800d0082023431782fd01ea033c3038095011e166425c8dfd1e5a393c69c8bd91c75023e1038203025e00b2020cb8d1f22203c31880e705fa0254301820b0971003601b8035010204ec38080cf00420cec00680c90d1e3efc1b58124801b1c04067802106760ebc0208689011e02b41228b8d005a03d4163862f11022084413872f034613a4033800d01e6014c2478797062e0a643e440ad8aa2033c010833b01c60e642a28d93019618a4317849d0a3203d427980e1027a04a483083310059023e34485510676052404780e30a8a3edc065408f848a2e3401680f5072a0962020c701075e4844413872f09f6038c1228767005900de38a8040806b00dc01a80419f9e0bf201ac037039e060c00e80cf0676052c01a804105fa0d7c04780f502b60d7c3038bb50af6063c62281311b95023e191812b0e4203240bd84ed00a6106c6f04041819e007419d83af1f1e1d643d5808f07b60e64020408f803a033c04680ad1f1e1d74395814b0676073c0478067057a03d4278860706be035c06d810f0192088436a80cb058a2e2a087c35f0c0e378c64881390196057c36e86e509fe13840878053087a37820afc60702bd036e1af8607030605ec648813901b6032c0afc68100b2196c24c81178a8603ca06dc6dd09ca1b9206bc0cf0676060c07185451b96032c0bd86830b85023e00e80cf015a052c19d81cf03060e9427882010c0e0d7c2bd808f02ee372a056cf8f0eb21eac19d83af07be13ec020c39701c6019c17a82fc806b00740168395019e052c19d803700821bb401a80ad01ae15aa01ac33b021a044c08b80e30196114412980c900ce00d485482bd0d121c8407a40ad90521f8c4158803005a0e54163814b06760ebc05687530eb61e543d6819703a2213c18b85d3102606ba056c02d072a0b1c0a5833b0f1e0b9417081f50b52036c0649239015a03d41f587aa81b70cec08590a90d1a19c2056d2390572114407a837f019615dc2a280670fda038a020c01d005a0e5406782c706760ebc0468f8f008213dc3ad875901921e3c1b887ab035e036c056860709e1036e0868113022e038c0658cbf04a619b413b8066815b0b6c34486ef0bea13fc84b40978306071408983f2806f1c54380801d019e052c383808d09ee025c6468399072a0e5c01b821f0c52038c01680670536030c07a82b501b6037c056415b8a96019a0acc351084905567a38f48806300c41f241539522026a062c0a30a8e03120a8c3cb23e505161e5859c8287004c17e412987a232ec15a8149025104ee383808c8223182c504863e817f044405f892a82673a2c74984311a9d04be20180668233154408c81e08253087c4294023825210743fa80228253107409484430856358a094cd59086e3a82093c225217104961da845a823f047c21e84311d61047e76184491d4503fe07f854d030a04a426e410b8a0a042a08dc067241e04cc492410f878231d40ea410b867a045c2cb4109874e216a082c5af0b6a1972081c54701e500260048960820300242f940fd8012232207bc0091e5103d60048a4081e7002455840e38012254a06bc0090e09033e0048a828197002455b40c980122aea062c00914c502ee0048a508173002448340b78012) (ReplayFast.packedGroup 6 0x26a004c039093600242aa81bd028a03c41bd80a1209602d200cc1bd001200e424c849b06ee0e34137827108ae439407780eb017a3b8c0a285b7046e192400c811b0aaa12d47f180828033024c21d84e700f9002624d80170c72006400d805724860dbc00480eb0b4d006e00c860709320184138849b0072018c383863907a6005c33486110036195429488470c4e148c2da803280c30064303801907a618e4159822f23ee05542fb849b002e217407680390e0e19a403080790155018607e817b1a4637540808dce8033018405386390936005c1bb9065003200242db8ee280c318e41e9849b002e018c24c8a090b2219443088529010e09c41c485b30b6a1324030807e810f0f4c31c85f70936005c42e91f716b203ac1028283001101fe24c91bb07a618e43288063093619a400d864f007248740194075811a0bbc07a406989360bf2031d1bd00c500a6014825c80c7126c071849902050136005800c806705ec07e8dcf1baa03846e640299eba024200cc49b0019002e7cd82830015004e03382bd01e9002e00580290286006400586530932004c38084f1075232c41aa8607078e188417f86831efd004e01080190066008400c806700260b7c0464033815e02c416f809c8033002c00c802980c600d200cc0290ca6126431280c708f2033484881ed06aa0224026400b8196002c8de80328017019c034803901ea005c04683cd001620bc05f924b0042034c06482bd083e1c041aa8075003101c61aa82fc8027004c07a4069819600ce2a280e2803710848218c5d00e100660348e7516be3a0200bc08f002e006400683d7237a002200bc08f002e0066006802101ee0d3c0564017811e032406580170102019c0068019243a2ef41fc80f480330ecc00682bd01ea0bf401980b9021614dc2ee802c802f436c06c8707101e409c05d8f910c62154c0df86e70cae46fa005c2fd0036005c17e854d01ae071c77180bd0166021c005401785fa01fc87f8123026a09141128127002e0062045c395004101fe0a4801f00fe0bf405e882f013e0da40518e0a80ff0524061808b00fe051c0f2407f8292030c074807f017a022c05980e5028e42e2072cee301ca076c00c408b8072022a074c149003e030c01c80e90117022c09e40e9817a20bc04f80e906d2028c696414985fa15340e581c709de0dcc06c80e5007e4812074c0e901de079485c84bf1dc5051e07581a6828b3f5426c413d905e0082073c0e71cf1047e08f8eaa81cf351c0738e7c8277126c90781c306862abc55a813980a604447154133867626da098cd2f020e34da097c131025e043c0838d5082633a2c6a780251d3104be6a580db1d1904ae0878e2e824b37b40878de6823b1b64183411ba3b2410c8d98f18820b041406e80ff1ab904166b2810f1d49013e08d8d32809738cc72380dd1c7d004609280111c5e037471c4011820e03e47144009811e016c90e8009066a004400480b9009e1a7c04783350e0e181c1c785270dc500267cd8021025600b4071812b023a0024025811301ea020409780c9020a165a097c6af0e02223a095c34b002104a674c8e8b01c23a4a092ce351c560384721411f9ad6039c75e411d81723c9400f411986e6415a02bc34d0456015a04cc0990147028c04c89b30672269a050c0a10231046e72180251c5502161308263210e021208cc46508ad009622480248223123c012410f88860092083c441004904162858024820310f401240ff886e009207cc4350049039e218802481c310bc01240dd8856009206dc44f0049015602a839e81af047407f40bfa4920caa05dc4eb07ed02de1e0856c815b1c2c0e640a9877e07c2051c33d0676269204cc3e311a1023e04787090ac9024e0ba80df046e0512047c54f07020032045c101015d02168b5802280f30d5c1b3824080d701ac0a9401780d6316483b8178801f003c00b809a808b011401240698836009202bc3cb1f0901560c180be808b04cc6a68d4b086e3a22020c105082900e60d985fd171a038401c91b3004a015c07880f924920114049804100d20154303844480d3038401c804507a21f2c7794039808a0c4c5c680e10bfa021459888a5011e02141e880e10bfa2e34022808b01263bcc29681bf00720e9c87f8b0b09120e4417b838700f201a407c864901231114012408f81a20bdc0474085a38e050a022d1c70122004c04280e10baa007c02785fd028e011404980e3206a00b2049d1c70126004c006409387a203847798529171a17f48e380850122051c1a585d50642011409e871106f209a413785f10b42046c044877b0c92024c077827c81270094078804917a20bca048d1c70019023e07083d10bae0d7c1458c07014a19ec048408b8592041a042c0e107a2491402b85fd01e2055c0ae80b500b5008e011802481070bcc01240538802009601280530e2e020c4a385450a8e2a8c54f8521244d020e01282e3010500960128a888107009454480530936430c086882f0e3215a479583ed242e13fc0d683ad07860cd400f89731f9e16544ac4025804a2aac90a8052804b009491f8052804b014c900808b00a614844e48025154a2a8c47e810b010a15144a34025954a25d4029849b0c0e1c4c015808319621bb48e3801b0966044480d857f0bc6177c5da80050d0e1a3c0128a7681174834029408594b6)) (q (ReplayFast.packedGroup 6 0x1e00186d30002006c003803708e9001e00080030da6001c0158c5d0d821b3400d8fd9002600f40248017065e14a48108607052a2ddc04c805f1c39001e015800318ba1b4c00d8066800b003c00e40038056006c0028013001a016c01c88d900060092002c01b005642d40084003825e062c0988d328003000c01590b5000e00b40008023000a000c009801f0056003400a8beb03162b42003c0070066001c01080230056000c009801f003600348ec908700ae016c004400180160002011c42300050016015800518ba000a010c0650005001600d800500160092002c003005642d2001c00b0046006c01f803b0da61b0400580230026007c00d802b001a01040018021000a00a4007802f065e011c01a813f0c0e06aa01ac055006a061c6e283d91b7100d67348545062a29ea017c01b0da600ac0078013001a00bc12781e9023a0d641a0804a805300340a6812c800b0084001804100761b040118013003e006c006802900b20014576814080531b4c00d802b006a140c1e6860702663a42010c02b0042003455a8053155d0086009801f001a05340a78029000a010c4bd40058076006c00586d300820014007c04500420f6402640058076004c00186c10d9a008c7ec800d0c0e003c01a8cc1000a0df426a805d0132386a014c013003e0534011806100522eb2030c00d12f6014c4bc400380761b4c00580330026007c0158003029a25e401580030da600cc006814d0a8625ea02cc05509aa3a240c38dc080ab3a3c0c38dc28083002c00d8fd9005600340208a8b02722a3a020c013004601047ec801f029e00a45d68a728083004c00f8fd9008205344b840419fb200ac54b403b8016006c00840238016008c01580410fba00a401d40418046004c00f801b1fb2003402080590da644dc034811d038e012c02a81151c360c9428180dd1c39012e6df8dbb01ba36f2020c02300c2384400d8fd9002600340088db10da644dc034804b023a071c02040618046006c7ec8013001a004403086d3226e01a4025811d038e0f6402a8daf01ba36b2034c03d0c0e109a011c01b00461b4c033c021008a3f6402683d9003901061ec80548037002c006801b000e0102032c02b18b900260978025065e002403d831112ad00e62118010804b00e4092802501b63792031c04f01b604aa02cc05902510136005804d01cd01860058e111c1e0374706405780de015a02cc05901ba041c74a405f9c32037470d405d86060c141d2891680b7002c04240599d1a03e4744405780161edc028d0a30cb5013602680dd021e3512026cd4301fe39da023c8c5008e24ea024c06d219900fe6e8803f1b9d011e0a7814b1221010e029896a807f03746e6403b8fba0bdc01f83cd02d20a0201ccd271a4a041c6944019800e0062001c13b000500de8638002806b1a440014033834a000a018c609000500b62af80028057147400140298a9a000a013c495000500662b48002802f159c00140138a4a000a006c52100050026004800d1ad2041c6b8400d804a043c76840099d66356c06d8ea88003000c0008701116d001e389800385fa001c1eb8003001a0d54303838f002d001e7ed801c8007003400e808d0006038c0038013001203240268081178205b407a4009804e02e400c804d0102318400480cf0c26032a013c0c10019006602680810676033c5e082fd058203d2009c0070006038c046804d01020074380800d00160d2c060861305fa08c4303806700560c3c07a816d00e61852004c04d010214142a1859701e604340844007801a02340268081003a001c07a8bc10c5e1e0c380806703f203cc0888074800f001c00c80b8800f000c071808d005a007419e808b009a020417e835504560024380800b00ba181c0038cb0800702340268081003a07141cc800d000600b401380b9067a044c0148dab0282194c00487010016004c01d82fd0c0e32c41158006802700740268081011a0e640068003005a009c05c833d0052002438081c51c16004c0fc803480132f04004402980e20032013c1c500b6059c0064009816e03d2001c01d011a003402680810006019c18780f500120b240268081011a0d2c17e8ca50ade1c042a38cb100be03ca001c00d009a02040468027178203d413482bf02a2000a013c00b074a0b240268081011a1c041a58065041e03d439286890a8a032c329847f00ee478c081401b8086006a010c105023d006e02480fa8017126c00580370041002e031849b00ce003400480f504ce002c04083bd01aa123400980a9054e32d404640198af20bf2004c49b0932002408b80ca80130f2c00c80290032006c0ac83cb0ca6016405285810012048401880270831002600c801b02b201641e58653014a126c004849905fa00e400f80e304562054330809506aa04641c288910d0a1f740628113012e369c6d48db31b1a0cf43c340318a460d5c028401b803200241e58063093203c48bc86050036034402480910053192415a82b704720e141bb838b0ca61804018401b8032126c137881505f900661e5801b070a0aa4014801900d235247d940298936181c17e401b81be0f2c24d8155003219241b782fc803303b424c8069045600a2004c00901d616ec0e3400980320f2c0a882b1056e2054319801b0012127407880bd016610ec0238214803703bc91b81c7026e) (q (ReplayFast.packedGroup 1 0x1b5c002800300de0142002c0010db200ea001c04f00c604c2000c001004e00ac0018c5d0da6000400d8fd90026001c018800900d60012004c6070005) (ReplayFast.packedGroup 0 0x580190056006c00580010db2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30218 : (runProg 6 (evenMask 217) (s30218,get4 s30218 0) p30218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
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
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h62 h72 h80 h88 h100 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30218 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,(R (R (R Z5471 u62 62) u100 100) u126 126),Z920,Z920⟩,⟨Z1723,(R (R Z6328 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7410 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z4385,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1119,(R (R Z5696 u62 62) u126 126),Z1119,Z1119⟩,⟨(R u39 Z1987 39),(R Z6476 u88 88),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z2987 124),(R Z7659 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5040 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,Z6020,Z1355,Z1355⟩,⟨Z2243,Z6654,Z2243,Z2243⟩,Z3264⟩,⟨⟨Z564,(R (R Z5305 u62 62) u126 126),Z564,Z564⟩,⟨(R u93 Z1491 93),Z6170,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2507 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z957 u20 20),Z5526,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6362,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u120 Z2772 120),(R (R Z7439 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4556 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1165,(R Z5760 u100 100),Z1165,Z1165⟩,⟨(R u109 Z2116 109),Z6534,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3033 124),Z7735,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z489,Z5093,Z489,Z489⟩,⟨Z1394,(R Z6056 u88 88),Z1394,Z1394⟩,⟨(R u124 Z2280 124),Z6763,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3320⟩,⟨⟨Z594,(R Z5335 u20 20),Z594,Z594⟩,⟨(R u93 Z1528 93),Z6206,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2527 49),Z7151,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4248 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z986,(R (R Z5579 u62 62) u126 126),Z986,Z986⟩,⟨Z1830,(R Z6404 u88 88),Z1830,Z1830⟩,⟨(R u120 Z2867 120),(R (R Z7461 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u72 Z286 72),Z4910,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z5954,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2182,Z6570,Z2182,Z2182⟩,⟨(R u124 Z3086 124),Z7781,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z508,Z5143,Z508,Z508⟩,⟨(R (R Z1438 u20 20) u60 60),Z6090,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u46 (R u45 Z2333 45) 46),Z6817,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,Z3375⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5371 u20 20) u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1569 29),Z6252,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2575,Z7248,Z2575,Z2575⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4315,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1040 u88 88),Z5619,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1943,Z6438,Z1943,Z1943⟩,⟨(R u49 Z2895 49),(R (R Z7488 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4964 u62 62) u126 126),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1328,Z5986,Z1328,Z1328⟩,⟨Z2223,Z6608,Z2223,Z2223⟩,(R u124 Z3102 124)⟩,⟨⟨Z545,Z5230,Z545,Z545⟩,⟨(R u124 Z1455 124),Z6128,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2482 u110 110),Z6849,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3465⟩,⟨⟨(R Z772 u80 80),Z5422,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1630 u16 16),(R (R Z6296 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2613 113),Z7344,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3849,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,Z5480,Z924,Z924⟩,⟨Z1737,(R (R Z6336 u16 16) u80 80),Z1737,Z1737⟩,⟨(R u49 Z2682 49),(R (R Z7422 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z4414 u62 62) u126 126),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1140,(R (R (R Z5715 u62 62) u100 100) u126 126),Z1140,Z1140⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u47 47),Z6494,(R (R u39 (R Z2001 u37 37) 39) u47 47),(R (R u39 (R Z2001 u37 37) 39) u47 47)⟩,⟨Z2999,Z7688,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5056 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1359,Z6032,Z1359,Z1359⟩,⟨Z2249,Z6662,Z2249,Z2249⟩,(R u124 Z3296 124)⟩,⟨⟨Z569,(R Z5315 u20 20),Z569,Z569⟩,⟨(R u93 Z1495 93),Z6180,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),Z7015,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3887,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z962,Z5533,Z962,Z962⟩,⟨(R Z1817 u103 103),Z6374,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2787,(R (R Z7444 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z247,(R (R Z4616 u62 62) u126 126),Z247,Z247⟩,⟨Z1186,(R (R (R Z5781 u62 62) u100 100) u126 126),Z1186,Z1186⟩,⟨Z2136,Z6542,Z2136,Z2136⟩,⟨Z3038,Z7746,Z3038,Z3038⟩⟩,⟨⟨Z496,(R (R Z5113 u62 62) u126 126),Z496,Z496⟩,⟨Z1407,Z6066,Z1407,Z1407⟩,⟨(R u109 Z2318 109),Z6773,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3328⟩,⟨⟨Z605,(R (R Z5342 u20 20) u100 100),Z605,Z605⟩,⟨(R u93 Z1534 93),Z6216,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4259 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1019,Z5592,Z1019,Z1019⟩,⟨Z1834,Z6414,Z1834,Z1834⟩,⟨(R u120 Z2872 120),(R (R Z7468 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z290,Z4932,Z290,Z290⟩,⟨(R u93 Z1281 93),Z5962,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2187 u110 110),Z6578,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u124 Z3090 124),Z7795,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z512,Z5158,Z512,Z512⟩,⟨Z1442,Z6098,Z1442,Z1442⟩,⟨(R u109 Z2409 109),(R Z6828 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3417⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R (R (R Z5380 u20 20) u62 62) u100 100) u126 126),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u93 Z1583 93),Z6260,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2579 49),Z7291,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4328,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R (R Z5636 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1957,Z6448,Z1957,Z1957⟩,⟨(R u113 Z2934 113),Z7578,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4989 u62 62) u126 126),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1336,Z5994,Z1336,Z1336⟩,⟨Z2230,Z6616,Z2230,Z2230⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z550,(R Z5248 u100 100),Z550,Z550⟩,⟨Z1460,Z6136,Z1460,Z1460⟩,⟨(R (R Z2487 u80 80) u110 110),Z6861,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5433 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1655 u80 80),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2617 113),Z7361,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3857,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,(R (R Z5497 u62 62) u126 126),Z928,Z928⟩,⟨(R Z1760 u100 100),(R (R Z6346 u16 16) u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2731,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z175,Z4419,Z175,Z175⟩,⟨(R Z1145 u88 88),Z5733,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z2032 39),Z6502,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z3020 u60 60),Z7696,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z465,Z5067,Z465,Z465⟩,⟨Z1370,Z6040,Z1370,Z1370⟩,⟨Z2257,Z6678,Z2257,Z2257⟩,Z3300⟩,⟨⟨Z580,(R Z5322 u20 20),Z580,Z580⟩,⟨(R u93 Z1499 93),Z6190,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2515 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4134,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z970,(R Z5545 u100 100),Z970,Z970⟩,⟨Z1822,Z6382,Z1822,Z1822⟩,⟨(R u120 Z2815 120),(R (R Z7451 u16 16) u80 80),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z270 u8 8),Z4676,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1195 u88 88),(R (R Z5809 u62 62) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2156,Z6550,Z2156,Z2156⟩,⟨Z3051,Z7755,Z3051,Z3051⟩⟩,⟨⟨Z500,Z5120,Z500,Z500⟩,⟨Z1411,Z6074,Z1411,Z1411⟩,⟨(R u109 Z2322 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3341⟩,⟨⟨(R Z612 u80 80),(R (R (R Z5350 u20 20) u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1555 29),Z6228,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2552 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3618⟩⟩,⟨⟨⟨Z87,(R Z4270 u20 20),Z87,Z87⟩,⟨Z1029,Z5603,Z1029,Z1029⟩,⟨Z1838,Z6422,Z1838,Z1838⟩,⟨(R u120 Z2880 120),(R (R Z7477 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z298,(R Z4941 u20 20),Z298,Z298⟩,⟨(R u93 Z1293 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2198,Z6586,Z2198,Z2198⟩,⟨(R u124 Z3094 124),Z7806,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z524,(R (R Z5181 u62 62) u126 126),Z524,Z524⟩,⟨(R u124 Z1446 124),(R (R Z6110 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2421 109),Z6833,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3432⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R (R Z5401 u20 20) u62 62) u126 126),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z6272,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2589 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4336,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z5654,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1969,(R Z6458 u88 88),Z1969,Z1969⟩,⟨(R (R Z2967 u60 60) u62 62),Z7614,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z5002 u100 100),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1345,Z6002,Z1345,Z1345⟩,⟨Z2235,Z6626,Z2235,Z2235⟩,(R (R Z3234 u47 47) u61 61)⟩,⟨⟨Z556,(R (R Z5266 u62 62) u126 126),Z556,Z556⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6144,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u49 Z2494 49),Z6872,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5441 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1659,(R (R Z6312 u16 16) u80 80),Z1659,Z1659⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7382,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z932,Z5512,Z932,Z932⟩,⟨Z1765,(R Z6354 u88 88),Z1765,Z1765⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z7434 u16 16) u80 80),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R u72 Z184 72),Z4536,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1154,(R (R Z5745 u62 62) u126 126),Z1154,Z1154⟩,⟨(R u120 (R u72 Z2072 72) 120),Z6516,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u124 Z3029 124),Z7706,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z478,(R (R Z5078 u20 20) u100 100),Z478,Z478⟩,⟨Z1382,Z6048,Z1382,Z1382⟩,⟨(R u124 Z2271 124),Z6696,(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u120 Z3310 120)⟩,⟨⟨(R Z588 u16 16),(R (R Z5330 u20 20) u100 100),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1503 29),Z6198,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2523 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4194,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,(R (R Z5557 u62 62) u126 126),Z980,Z980⟩,⟨Z1826,Z6392,Z1826,Z1826⟩,⟨(R u120 Z2822 120),(R (R Z7455 u16 16) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z281,(R (R Z4730 u62 62) u126 126),Z281,Z281⟩,⟨(R Z1199 u88 88),(R (R Z5852 u62 62) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2171,Z6560,Z2171,Z2171⟩,⟨(R u124 Z3082 124),Z7769,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z504,Z5126,Z504,Z504⟩,⟨Z1416,Z6082,Z1416,Z1416⟩,⟨(R u109 Z2326 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3355⟩,⟨⟨(R Z616 u80 80),(R (R (R Z5361 u20 20) u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1565 29),Z6242,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2556 113),(R Z7228 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4306 u20 20) u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1036 u88 88),(R Z5611 u100 100),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1924,Z6430,Z1924,Z1924⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7484 u16 16) u80 80),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u72 Z328 72),(R (R (R Z4950 u20 20) u62 62) u126 126),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1321,Z5978,Z1321,Z1321⟩,⟨(R (R Z2212 u41 41) u47 47),Z6600,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨(R u124 Z3098 124),Z7829,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z541,(R (R Z5198 u20 20) u100 100),Z541,Z541⟩,⟨Z1450,Z6118,Z1450,Z1450⟩,⟨(R u46 Z2447 46),Z6842,(R u46 Z2447 46),(R u46 Z2447 46)⟩,Z3460⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R Z5411 u20 20),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1624,Z6282,Z1624,Z1624⟩,⟨(R u113 Z2603 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4378,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1107,(R (R Z5678 u62 62) u126 126),Z1107,Z1107⟩,⟨(R Z1975 u110 110),(R Z6468 u88 88),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u124 Z2975 124),(R Z7644 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z5007,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1350,Z6012,Z1350,Z1350⟩,⟨Z2239,Z6638,Z2239,Z2239⟩,Z3259⟩,⟨⟨Z560,(R (R Z5283 u62 62) u126 126),Z560,Z560⟩,⟨(R u93 Z1487 93),Z6152,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2499 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3505⟩,⟨⟨(R Z905 u20 20),(R (R Z5452 u62 62) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6320 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z7403 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3843,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z921,(R Z5472 u100 100),Z921,Z921⟩,⟨Z1733,(R (R Z6330 u16 16) u80 80),Z1733,Z1733⟩,⟨(R u120 Z2667 120),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z163 u8 8),Z4386,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1127,(R (R Z5700 u62 62) u126 126),Z1127,Z1127⟩,⟨(R u39 Z1996 39),(R Z6478 u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2988 124),(R Z7660 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z440 65),Z5042,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,Z6022,Z1356,Z1356⟩,⟨Z2244,Z6656,Z2244,Z2244⟩,Z3274⟩,⟨⟨Z565,(R (R Z5312 u62 62) u126 126),Z565,Z565⟩,⟨(R u93 Z1492 93),Z6172,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),Z6991,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z958 u20 20),Z5527,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6364,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u120 Z2773 120),(R (R Z7440 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4582 u62 62) u100 100) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,(R (R (R Z5772 u62 62) u100 100) u126 126),Z1167,Z1167⟩,⟨(R u109 Z2121 109),Z6536,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3034 124),Z7737,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z491,Z5096,Z491,Z491⟩,⟨Z1395,Z6058,Z1395,Z1395⟩,⟨(R u124 Z2284 124),(R (R Z6764 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3323⟩,⟨⟨Z595,(R (R (R Z5338 u20 20) u62 62) u126 126),Z595,Z595⟩,⟨(R u93 Z1529 93),Z6208,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2528 49),Z7157,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4254 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z988,(R (R Z5586 u62 62) u126 126),Z988,Z988⟩,⟨Z1831,Z6408,Z1831,Z1831⟩,⟨(R u120 Z2868 120),(R (R Z7462 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4911 u100 100),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z5956,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R Z2183 u110 110),Z6572,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u124 Z3087 124),Z7783,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z509,(R (R Z5146 u62 62) u126 126),Z509,Z509⟩,⟨(R (R Z1439 u20 20) u60 60),Z6092,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u46 (R u45 Z2334 45) 46),(R Z6819 u88 88),(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,Z3378⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5372 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),Z6254,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2576 49),Z7255,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4316,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1041 u88 88),Z5620,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1951,Z6440,Z1951,Z1951⟩,⟨(R u113 Z2921 113),Z7530,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z340,Z4967,Z340,Z340⟩,⟨Z1329,Z5988,Z1329,Z1329⟩,⟨Z2224,Z6610,Z2224,Z2224⟩,(R u124 Z3103 124)⟩,⟨⟨Z546,(R (R Z5233 u62 62) u126 126),Z546,Z546⟩,⟨(R u124 Z1457 124),Z6130,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6850,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3467⟩,⟨⟨(R Z773 u80 80),Z5424,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1631 u16 16),(R (R Z6298 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2614 113),Z7347,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3850,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z925,Z5488,Z925,Z925⟩,⟨Z1755,(R (R Z6340 u16 16) u80 80),Z1755,Z1755⟩,⟨(R u113 Z2708 113),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z4416 u62 62) u126 126),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R Z1142 u88 88),Z5719,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u39 Z2002 39) u47 47),Z6496,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z3011,Z7689,Z3011,Z3011⟩⟩,⟨⟨Z455,Z5058,Z455,Z455⟩,⟨Z1360,Z6034,Z1360,Z1360⟩,⟨Z2251,Z6668,Z2251,Z2251⟩,(R u124 Z3297 124)⟩,⟨⟨Z573,(R (R Z5317 u20 20) u100 100),Z573,Z573⟩,⟨(R u93 Z1496 93),Z6182,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2512 113),Z7021,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3888,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z967,(R (R Z5540 u62 62) u126 126),Z967,Z967⟩,⟨Z1819,Z6376,Z1819,Z1819⟩,⟨(R u39 Z2801 39),(R (R Z7445 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z256,Z4652,Z256,Z256⟩,⟨Z1190,(R (R (R Z5788 u62 62) u100 100) u126 126),Z1190,Z1190⟩,⟨Z2150,Z6544,Z2150,Z2150⟩,⟨Z3042,Z7747,Z3042,Z3042⟩⟩,⟨⟨Z497,Z5116,Z497,Z497⟩,⟨Z1408,Z6068,Z1408,Z1408⟩,⟨(R u109 Z2319 109),Z6778,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3333⟩,⟨⟨Z606,(R Z5345 u20 20),Z606,Z606⟩,⟨(R Z1552 u126 126),Z6218,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2532 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4260 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R (R Z5596 u62 62) u126 126),Z1023,Z1023⟩,⟨Z1835,Z6416,Z1835,Z1835⟩,⟨(R u120 Z2874 120),(R (R Z7472 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z291,(R (R Z4935 u62 62) u126 126),Z291,Z291⟩,⟨(R u93 Z1286 93),Z5964,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2188 u110 110),Z6580,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u124 Z3091 124),Z7797,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z518,(R (R Z5163 u62 62) u126 126),Z518,Z518⟩,⟨(R u124 Z1443 124),Z6102,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2411 109),Z6829,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3422⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R Z5381 u20 20) u100 100),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u93 Z1590 93),Z6262,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2586 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4330 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1962,(R Z6452 u88 88),Z1962,Z1962⟩,⟨Z2942,Z7596,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z383 72),Z4991,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1341,Z5996,Z1341,Z1341⟩,⟨Z2231,Z6618,Z2231,Z2231⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z551,Z5249,Z551,Z551⟩,⟨(R u29 Z1469 29),Z6138,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2490 49),Z6862,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5434,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6306 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2626,Z7363,Z2626,Z2626⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,(R (R Z5501 u62 62) u126 126),Z929,Z929⟩,⟨(R Z1761 u100 100),(R (R Z6348 u16 16) u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2734,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z178 72),(R (R Z4462 u62 62) u126 126),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1146,(R (R Z5736 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u39 Z2035 39),Z6504,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z3023 u60 60),Z7697,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z471,(R (R Z5071 u62 62) u126 126),Z471,Z471⟩,⟨Z1376,(R (R Z6042 u16 16) u80 80),Z1376,Z1376⟩,⟨Z2260,Z6680,Z2260,Z2260⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z581,(R (R (R Z5325 u20 20) u62 62) u126 126),Z581,Z581⟩,⟨Z1500,Z6192,Z1500,Z1500⟩,⟨(R u113 Z2517 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4136,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,(R Z5546 u100 100),Z971,Z971⟩,⟨Z1823,Z6384,Z1823,Z1823⟩,⟨(R u120 Z2817 120),(R (R Z7452 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4688 u62 62) u126 126),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1196 u88 88),(R (R Z5816 u62 62) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2164,Z6552,Z2164,Z2164⟩,⟨(R u124 Z3079 124),Z7757,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z501,Z5121,Z501,Z501⟩,⟨Z1412,Z6076,Z1412,Z1412⟩,⟨(R u109 Z2323 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3351⟩,⟨⟨(R Z613 u80 80),(R Z5352 u20 20),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z6236 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2553 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3619⟩⟩,⟨⟨⟨Z88,(R (R Z4274 u20 20) u100 100),Z88,Z88⟩,⟨Z1030,(R (R Z5606 u62 62) u126 126),Z1030,Z1030⟩,⟨(R u109 Z1905 109),Z6424,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2883 120),(R (R Z7478 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z300,(R (R Z4942 u20 20) u100 100),Z300,Z300⟩,⟨(R u93 Z1299 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,Z6588,Z2199,Z2199⟩,⟨(R u124 Z3095 124),Z7814,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z531,(R (R Z5185 u62 62) u126 126),Z531,Z531⟩,⟨Z1447,(R (R Z6112 u16 16) u80 80),Z1447,Z1447⟩,⟨(R u109 Z2424 109),Z6839,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3433⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R Z5403 u20 20),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1594 93),Z6276,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2590 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4362 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1091,(R (R Z5661 u62 62) u126 126),Z1091,Z1091⟩,⟨(R Z1971 u110 110),(R Z6460 u88 88),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2969 u60 60) u62 62),Z7617,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5003,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1347,Z6004,Z1347,Z1347⟩,⟨Z2236,Z6630,Z2236,Z2236⟩,(R (R Z3235 u47 47) u61 61)⟩,⟨⟨Z557,(R Z5271 u100 100),Z557,Z557⟩,⟨(R u93 Z1484 93),Z6146,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2495 49),Z6877,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5442,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6314 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R (R Z7399 u16 16) u80 80) u88 88),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,(R (R Z5519 u62 62) u126 126),Z933,Z933⟩,⟨(R u39 Z1770 39),(R Z6356 u88 88),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u120 Z2763 120),(R (R Z7435 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z4546 u62 62) u126 126),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1155,(R (R Z5752 u62 62) u126 126),Z1155,Z1155⟩,⟨(R u120 (R u72 Z2076 72) 120),Z6520,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u124 Z3030 124),Z7711,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z483,(R Z5082 u20 20),Z483,Z483⟩,⟨Z1383,Z6050,Z1383,Z1383⟩,⟨Z2272,Z6704,Z2272,Z2272⟩,Z3317⟩,⟨⟨(R Z590 u16 16),(R Z5331 u20 20),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1505 29),Z6200,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2524 49),(R (R Z7081 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4196,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z981,(R (R Z5570 u62 62) u126 126),Z981,Z981⟩,⟨Z1827,Z6396,Z1827,Z1827⟩,⟨Z2828,(R (R Z7457 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z282,Z4904,Z282,Z282⟩,⟨Z1200,(R (R Z5855 u62 62) u126 126),Z1200,Z1200⟩,⟨Z2176,Z6562,Z2176,Z2176⟩,⟨(R u124 Z3083 124),Z7770,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z505,Z5132,Z505,Z505⟩,⟨Z1419,Z6084,Z1419,Z1419⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z6791 u16 16) u80 80),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3357⟩,⟨⟨(R Z617 u80 80),(R (R Z5363 u20 20) u100 100),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1566 29),Z6244,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2557 113),Z7238,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4308 u20 20) u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1037 u88 88),(R (R (R Z5615 u62 62) u100 100) u126 126),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1936,Z6432,Z1936,Z1936⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z7485 u16 16) u80 80),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4951 u20 20),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1322,Z5980,Z1322,Z1322⟩,⟨(R Z2214 u47 47),Z6602,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u124 Z3099 124),Z7831,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z542,(R (R (R Z5206 u20 20) u62 62) u126 126),Z542,Z542⟩,⟨(R u124 Z1452 124),Z6120,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u46 Z2449 46),Z6846,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3462⟩,⟨⟨Z767,(R (R (R Z5417 u20 20) u62 62) u126 126),Z767,Z767⟩,⟨(R Z1627 u16 16),Z6284,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2604 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4380,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1108,Z5687,Z1108,Z1108⟩,⟨(R Z1976 u110 110),(R Z6470 u88 88),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u124 Z2976 124),(R Z7651 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R (R Z5010 u62 62) u126 126),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1351,Z6014,Z1351,Z1351⟩,⟨Z2240,Z6640,Z2240,Z2240⟩,Z3260⟩,⟨⟨Z561,(R (R Z5296 u62 62) u126 126),Z561,Z561⟩,⟨(R u93 Z1488 93),Z6154,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2503 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3506⟩,⟨⟨(R Z906 u20 20),(R (R Z5462 u62 62) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6322 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z7406 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3845,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,Z5474,Z922,Z922⟩,⟨Z1735,(R (R Z6332 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u124 Z2669 124),(R (R Z7419 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4387,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1128,(R (R Z5707 u62 62) u126 126),Z1128,Z1128⟩,⟨(R (R u39 (R Z1998 u37 37) 39) u47 47),(R Z6480 u88 88),(R (R u39 (R Z1998 u37 37) 39) u47 47),(R (R u39 (R Z1998 u37 37) 39) u47 47)⟩,⟨Z2992,(R Z7666 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5045 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1357,Z6024,Z1357,Z1357⟩,⟨Z2246,Z6658,Z2246,Z2246⟩,(R (R (R Z3285 u56 56) u60 60) u62 62)⟩,⟨⟨Z567,(R Z5313 u20 20),Z567,Z567⟩,⟨(R u93 Z1493 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),Z7008,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z959 u20 20),(R (R Z5530 u62 62) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6366,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2776 120),(R (R Z7442 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4584 u62 62) u100 100) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1170,(R (R (R Z5777 u62 62) u100 100) u126 126),Z1170,Z1170⟩,⟨(R u109 Z2122 109),Z6538,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3035 124),Z7740,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z492,(R (R Z5100 u62 62) u126 126),Z492,Z492⟩,⟨Z1402,Z6062,Z1402,Z1402⟩,⟨(R u124 Z2287 124),Z6769,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3324⟩,⟨⟨Z599,(R Z5340 u20 20),Z599,Z599⟩,⟨(R u93 Z1531 93),Z6210,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2529 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4256 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1017,(R Z5588 u100 100),Z1017,Z1017⟩,⟨Z1832,Z6410,Z1832,Z1832⟩,⟨(R u120 Z2869 120),(R (R Z7466 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u72 Z288 72),Z4915,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1254,Z5958,Z1254,Z1254⟩,⟨(R Z2184 u110 110),Z6574,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u124 Z3088 124),Z7790,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z510,(R Z5148 u100 100),Z510,Z510⟩,⟨Z1440,Z6094,Z1440,Z1440⟩,⟨(R u46 (R u45 Z2336 45) 46),(R Z6820 u88 88),(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,Z3382⟩,⟨⟨Z671,(R (R Z5373 u20 20) u100 100),Z671,Z671⟩,⟨(R u93 Z1581 93),Z6256,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2577 49),Z7256,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4318,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1042,(R (R Z5623 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1954,Z6442,Z1954,Z1954⟩,⟨(R u113 Z2928 113),Z7538,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z343,(R (R Z4977 u62 62) u126 126),Z343,Z343⟩,⟨Z1330,Z5990,Z1330,Z1330⟩,⟨Z2225,Z6612,Z2225,Z2225⟩,(R u124 Z3104 124)⟩,⟨⟨Z547,Z5234,Z547,Z547⟩,⟨(R u124 Z1458 124),Z6132,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6855,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3488⟩,⟨⟨(R Z774 u80 80),(R (R Z5429 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6300 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),Z7354,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3852,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R Z5492 u62 62) u126 126),Z926,Z926⟩,⟨Z1756,(R (R Z6342 u16 16) u80 80),Z1756,Z1756⟩,⟨(R u113 Z2719 113),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z172 72),Z4417,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1143 u88 88),(R (R Z5723 u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2030,Z6498,Z2030,Z2030⟩,⟨Z3015,Z7691,Z3015,Z3015⟩⟩,⟨⟨Z459,Z5059,Z459,Z459⟩,⟨Z1368,Z6036,Z1368,Z1368⟩,⟨Z2253,Z6674,Z2253,Z2253⟩,(R u120 Z3298 120)⟩,⟨⟨Z574,(R Z5318 u20 20),Z574,Z574⟩,⟨(R u93 Z1497 93),Z6184,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2513 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4114 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z968,Z5541,Z968,Z968⟩,⟨Z1820,Z6378,Z1820,Z1820⟩,⟨Z2805,(R (R Z7446 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z267,Z4656,Z267,Z267⟩,⟨Z1192,(R (R Z5800 u62 62) u126 126),Z1192,Z1192⟩,⟨Z2151,Z6546,Z2151,Z2151⟩,⟨Z3043,Z7748,Z3043,Z3043⟩⟩,⟨⟨Z498,(R Z5117 u100 100),Z498,Z498⟩,⟨Z1409,Z6070,Z1409,Z1409⟩,⟨(R u109 Z2320 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3335⟩,⟨⟨Z607,(R Z5346 u20 20),Z607,Z607⟩,⟨Z1553,Z6220,Z1553,Z1553⟩,⟨(R u113 Z2549 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4262 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1024,(R Z5598 u100 100),Z1024,Z1024⟩,⟨Z1836,Z6418,Z1836,Z1836⟩,⟨(R u120 Z2877 120),(R (R Z7473 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z292,(R Z4939 u20 20),Z292,Z292⟩,⟨(R u93 Z1287 93),Z5966,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z6582,Z2189,Z2189⟩,⟨(R u124 Z3092 124),Z7800,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z519,Z5172,Z519,Z519⟩,⟨Z1444,Z6106,Z1444,Z1444⟩,⟨(R u109 Z2412 109),Z6830,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3427⟩,⟨⟨(R Z722 u110 110),(R (R (R Z5388 u20 20) u62 62) u126 126),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1591 93),Z6264,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2587 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4332 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),(R (R Z5645 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1963,(R Z6454 u88 88),Z1963,Z1963⟩,⟨Z2946,Z7604,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z386 72),Z4997,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1342,Z5998,Z1342,Z1342⟩,⟨Z2232,Z6620,Z2232,Z2232⟩,Z3211⟩,⟨⟨Z554,Z5253,Z554,Z554⟩,⟨(R u29 Z1473 29),Z6140,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2491 49),Z6863,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5436,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6308 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2628,Z7371,Z2628,Z2628⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z930,(R (R Z5508 u62 62) u126 126),Z930,Z930⟩,⟨(R Z1762 u100 100),Z6350,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2757 u56 56),(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z4506 u62 62) u126 126),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1147 u88 88),Z5738,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 Z2070 120),Z6508,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u124 Z3026 124),Z7699,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z472,Z5072,Z472,Z472⟩,⟨Z1380,(R (R Z6044 u16 16) u80 80),Z1380,Z1380⟩,⟨(R Z2266 u60 60),Z6692,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z585,(R Z5328 u20 20),Z585,Z585⟩,⟨(R u29 Z1501 29),Z6194,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2521 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4182 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z972,(R (R (R Z5549 u62 62) u100 100) u126 126),Z972,Z972⟩,⟨Z1824,Z6386,Z1824,Z1824⟩,⟨(R u120 Z2818 120),(R (R Z7453 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4702 u62 62) u126 126),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1197 u88 88),(R (R Z5841 u62 62) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2166,Z6554,Z2166,Z2166⟩,⟨(R u124 Z3080 124),Z7762,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z502,Z5122,Z502,Z502⟩,⟨Z1413,Z6078,Z1413,Z1413⟩,⟨(R u109 Z2324 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3352⟩,⟨⟨(R Z614 u80 80),(R (R Z5353 u20 20) u100 100),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1557 29),Z6238,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2554 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4276 u20 20) u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1031,(R Z5608 u100 100),Z1031,Z1031⟩,⟨(R u109 Z1906 109),Z6426,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7481 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4943 u20 20),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1304,Z5974,Z1304,Z1304⟩,⟨Z2209,Z6592,Z2209,Z2209⟩,⟨(R u124 Z3096 124),Z7816,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z536,(R (R Z5192 u62 62) u126 126),Z536,Z536⟩,⟨(R u124 Z1448 124),Z6114,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R Z2433 u103 103),Z6840,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3434⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z5406 u20 20) u62 62) u126 126),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1595 93),Z6278,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2591 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4364 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,(R Z5666 u100 100),Z1095,Z1095⟩,⟨(R Z1972 u110 110),(R Z6462 u88 88),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2970 u60 60),(R Z7634 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5005,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1348,Z6008,Z1348,Z1348⟩,⟨Z2237,Z6632,Z2237,Z2237⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨Z558,(R (R (R Z5275 u62 62) u100 100) u126 126),Z558,Z558⟩,⟨(R u93 Z1485 93),Z6148,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2496 49),Z6880,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3501⟩,⟨⟨Z883,(R Z5444 u100 100),Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6316 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7400 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,Z5523,Z934,Z934⟩,⟨Z1789,Z6358,Z1789,Z1789⟩,⟨(R u120 Z2764 120),(R (R Z7436 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4548 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1158,(R Z5754 u100 100),Z1158,Z1158⟩,⟨(R u109 Z2110 109),Z6524,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3031 124),Z7733,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z486,(R (R (R Z5086 u20 20) u62 62) u126 126),Z486,Z486⟩,⟨Z1384,Z6052,Z1384,Z1384⟩,⟨(R u124 Z2274 124),Z6730,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3318⟩,⟨⟨(R Z591 u16 16),(R Z5333 u20 20),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1506 29),Z6202,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2525 49),Z7136,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4206,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z983,Z5571,Z983,Z983⟩,⟨Z1828,Z6398,Z1828,Z1828⟩,⟨Z2831,(R (R Z7459 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z284 72),(R Z4905 u20 20),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1203,(R (R Z5862 u62 62) u126 126),Z1203,Z1203⟩,⟨Z2177,Z6564,Z2177,Z2177⟩,⟨(R u124 Z3084 124),Z7775,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z506,(R (R Z5136 u62 62) u126 126),Z506,Z506⟩,⟨Z1425,Z6086,Z1425,Z1425⟩,⟨(R u46 (R u45 Z2330 45) 46),(R (R Z6792 u16 16) u80 80),(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,Z3359⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5367 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1567 29),(R Z6246 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2558 113),Z7239,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4313,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1038 u88 88),(R Z5616 u100 100),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1937,Z6434,Z1937,Z1937⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z7486 u16 16) u80 80),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u72 Z331 72),Z4953,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1323,(R Z5982 u88 88),Z1323,Z1323⟩,⟨Z2217,Z6604,Z2217,Z2217⟩,⟨(R u124 Z3100 124),Z7847,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z543,(R Z5212 u100 100),Z543,Z543⟩,⟨Z1453,(R Z6122 u88 88),Z1453,Z1453⟩,⟨(R (R Z2460 u16 16) u47 47),Z6847,(R (R Z2460 u16 16) u47 47),(R (R Z2460 u16 16) u47 47)⟩,Z3463⟩,⟨⟨Z768,Z5418,Z768,Z768⟩,⟨Z1628,Z6288,Z1628,Z1628⟩,⟨(R u113 Z2605 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3762⟩⟩,⟨⟨⟨Z139,(R Z4382 u100 100),Z139,Z139⟩,⟨Z1111,(R (R Z5691 u62 62) u126 126),Z1111,Z1111⟩,⟨(R u39 Z1983 39),(R Z6472 u88 88),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2982,(R Z7652 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z406,(R (R (R Z5019 u62 62) u100 100) u126 126),Z406,Z406⟩,⟨Z1353,Z6016,Z1353,Z1353⟩,⟨Z2241,Z6644,Z2241,Z2241⟩,Z3261⟩,⟨⟨Z562,Z5298,Z562,Z562⟩,⟨(R u93 Z1489 93),Z6156,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3527⟩,⟨⟨(R Z907 u20 20),(R Z5464 u100 100),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6324 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2661 120),(R (R Z7407 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3847,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z923,(R (R Z5479 u62 62) u126 126),Z923,Z923⟩,⟨Z1736,(R (R Z6334 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z7421 u16 16) u80 80),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R Z165 u20 20),Z4388,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1139,(R Z5710 u100 100),Z1139,Z1139⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u47 47),(R Z6484 u88 88),(R (R u39 (R Z1999 u37 37) 39) u47 47),(R (R u39 (R Z1999 u37 37) 39) u47 47)⟩,⟨(R Z2997 u126 126),(R Z7672 u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5049 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1358,Z6030,Z1358,Z1358⟩,⟨Z2247,Z6660,Z2247,Z2247⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨Z568,(R Z5314 u20 20),Z568,Z568⟩,⟨(R u93 Z1494 93),Z6178,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),Z7009,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3545⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨(R Z960 u20 20),Z5531,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1815 u100 100),Z6368,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2785 u126 126),(R (R Z7443 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z244,(R (R Z4614 u62 62) u126 126),Z244,Z244⟩,⟨Z1172,(R Z5778 u100 100),Z1172,Z1172⟩,⟨Z2133,Z6540,Z2133,Z2133⟩,⟨Z3037,Z7742,Z3037,Z3037⟩⟩,⟨⟨Z495,Z5106,Z495,Z495⟩,⟨Z1406,Z6064,Z1406,Z1406⟩,⟨(R Z2290 u100 100),Z6771,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3325⟩,⟨⟨Z600,(R Z5341 u20 20),Z600,Z600⟩,⟨(R u93 Z1532 93),Z6214,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2530 49),(R (R Z7189 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4258 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1018,Z5589,Z1018,Z1018⟩,⟨Z1833,Z6412,Z1833,Z1833⟩,⟨(R u120 Z2871 120),(R (R Z7467 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4919 u62 62) u126 126),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1255 29),Z5960,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2185 u110 110),Z6576,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u124 Z3089 124),Z7793,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z511,(R (R (R Z5155 u62 62) u100 100) u126 126),Z511,Z511⟩,⟨Z1441,Z6096,Z1441,Z1441⟩,⟨(R u46 (R u45 Z2338 45) 46),(R Z6821 u88 88),(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,Z3413⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z5376 u20 20) u100 100),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u93 Z1582 93),Z6258,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2578 49),Z7277,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4319,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),Z5632,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1956,Z6444,Z1956,Z1956⟩,⟨(R u113 Z2933 113),Z7551,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4980,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1335,Z5992,Z1335,Z1335⟩,⟨Z2229,Z6614,Z2229,Z2229⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z548,(R (R Z5245 u62 62) u126 126),Z548,Z548⟩,⟨(R u124 Z1459 124),Z6134,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6857,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3489⟩,⟨⟨Z776,Z5431,Z776,Z776⟩,⟨(R Z1654 u88 88),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2616 113),Z7356,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,Z5493,Z927,Z927⟩,⟨(R Z1759 u100 100),(R (R Z6344 u16 16) u80 80),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2720 113),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z173 72),Z4418,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1144 u88 88),Z5732,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z2031 39),Z6500,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z3018,Z7695,Z3018,Z3018⟩⟩,⟨⟨Z460,Z5061,Z460,Z460⟩,⟨Z1369,Z6038,Z1369,Z1369⟩,⟨Z2255,Z6676,Z2255,Z2255⟩,(R u120 Z3299 120)⟩,⟨⟨Z579,(R Z5321 u20 20),Z579,Z579⟩,⟨(R u93 Z1498 93),(R Z6188 u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2514 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4116 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,(R Z5542 u100 100),Z969,Z969⟩,⟨Z1821,Z6380,Z1821,Z1821⟩,⟨(R u39 Z2807 39),(R (R Z7447 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4666 u62 62) u126 126),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1193,(R (R Z5805 u62 62) u126 126),Z1193,Z1193⟩,⟨(R u46 Z2153 46),Z6548,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨Z3044,Z7753,Z3044,Z3044⟩⟩,⟨⟨Z499,Z5118,Z499,Z499⟩,⟨Z1410,Z6072,Z1410,Z1410⟩,⟨(R u109 Z2321 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3339⟩,⟨⟨Z611,(R Z5347 u20 20),Z611,Z611⟩,⟨(R u29 Z1554 29),Z6224,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2551 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4266 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1025,Z5601,Z1025,Z1025⟩,⟨Z1837,Z6420,Z1837,Z1837⟩,⟨(R u120 Z2878 120),(R (R Z7475 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z293,(R Z4940 u20 20),Z293,Z293⟩,⟨(R u93 Z1292 93),Z5968,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,Z6584,Z2197,Z2197⟩,⟨(R u124 Z3093 124),Z7802,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z522,(R (R Z5176 u62 62) u126 126),Z522,Z522⟩,⟨Z1445,Z6108,Z1445,Z1445⟩,⟨(R u109 Z2420 109),Z6831,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3430⟩,⟨⟨Z724,(R Z5397 u20 20),Z724,Z724⟩,⟨(R u93 Z1592 93),Z6268,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2588 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4334,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),(R (R Z5652 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1966,(R Z6456 u88 88),Z1966,Z1966⟩,⟨Z2956,Z7611,Z2956,Z2956⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z5000 u62 62) u126 126),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1344,Z6000,Z1344,Z1344⟩,⟨Z2233,Z6624,Z2233,Z2233⟩,Z3216⟩,⟨⟨Z555,(R (R Z5256 u62 62) u126 126),Z555,Z555⟩,⟨(R u29 Z1477 29),Z6142,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2492 49),Z6868,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5437,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6310 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7376,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,Z5510,Z931,Z931⟩,⟨Z1763,Z6352,Z1763,Z1763⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z181,(R Z4516 u100 100),Z181,Z181⟩,⟨Z1148,(R (R Z5741 u62 62) u126 126),Z1148,Z1148⟩,⟨(R u72 Z2071 72),Z6512,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z3028 124),Z7705,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z475,(R Z5074 u20 20),Z475,Z475⟩,⟨Z1381,Z6046,Z1381,Z1381⟩,⟨Z2269,Z6694,Z2269,Z2269⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z586 u16 16),(R Z5329 u20 20),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1502 29),Z6196,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,(R (R Z7078 u16 16) u80 80),Z2522,Z2522⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4184 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z979,Z5552,Z979,Z979⟩,⟨Z1825,Z6388,Z1825,Z1825⟩,⟨(R u120 Z2820 120),(R (R Z7454 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4704 u62 62) u126 126),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1198 u88 88),(R (R Z5845 u62 62) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2170,Z6556,Z2170,Z2170⟩,⟨(R u124 Z3081 124),Z7765,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z503,(R (R Z5125 u62 62) u126 126),Z503,Z503⟩,⟨Z1414,Z6080,Z1414,Z1414⟩,⟨(R u109 Z2325 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3353⟩,⟨⟨Z615,(R Z5357 u20 20),Z615,Z615⟩,⟨(R u29 Z1564 29),Z6240,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2555 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4294 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1035,(R Z5610 u100 100),Z1035,Z1035⟩,⟨(R Z1920 u103 103),Z6428,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7482 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4946 u20 20),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1307,Z5976,Z1307,Z1307⟩,⟨(R (R Z2211 u41 41) u47 47),Z6596,(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨(R u124 Z3097 124),Z7826,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z539,(R Z5196 u20 20),Z539,Z539⟩,⟨(R u124 Z1449 124),Z6116,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2435,Z6841,Z2435,Z2435⟩,Z3437⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z5410 u20 20) u62 62) u126 126),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1606,Z6280,Z1606,Z1606⟩,⟨(R u113 Z2602 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4374,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1096,(R (R (R Z5670 u62 62) u100 100) u126 126),Z1096,Z1096⟩,⟨(R Z1974 u110 110),(R Z6464 u88 88),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7643 u88 88),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z5006,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1349,Z6010,Z1349,Z1349⟩,⟨Z2238,Z6636,Z2238,Z2238⟩,Z3258⟩,⟨⟨Z559,(R Z5276 u100 100),Z559,Z559⟩,⟨(R u93 Z1486 93),Z6150,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2497 49),Z6882,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3503⟩,⟨⟨(R Z904 u20 20),Z5447,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6318 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z7402 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,Z5525,Z936,Z936⟩,⟨Z1811,Z6360,Z1811,Z1811⟩,⟨Z2770,(R (R Z7437 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z221 65),(R Z4554 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1160,(R (R (R Z5759 u62 62) u100 100) u126 126),Z1160,Z1160⟩,⟨(R u109 Z2115 109),Z6528,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3032 124),Z7734,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z488,Z5089,Z488,Z488⟩,⟨Z1385,(R Z6054 u88 88),Z1385,Z1385⟩,⟨(R u124 Z2278 124),Z6747,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3319⟩,⟨⟨Z593,(R Z5334 u20 20),Z593,Z593⟩,⟨(R u93 Z1527 93),Z6204,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2526 49),Z7145,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4246 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z985,(R (R Z5575 u62 62) u126 126),Z985,Z985⟩,⟨Z1829,(R Z6402 u88 88),Z1829,Z1829⟩,⟨(R Z2839 u103 103),(R (R Z7460 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z285 72),Z4908,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R Z5868 u62 62) u126 126),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2178,Z6566,Z2178,Z2178⟩,⟨(R u124 Z3085 124),Z7776,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z507,Z5141,Z507,Z507⟩,⟨(R (R Z1437 u20 20) u60 60),Z6088,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u46 (R u45 Z2331 45) 46),Z6805,(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,Z3373⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5368 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1568 29),(R Z6248 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2574,Z7240,Z2574,Z2574⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4314,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1039,Z5618,Z1039,Z1039⟩,⟨Z1940,Z6436,Z1940,Z1940⟩,⟨Z2893,(R (R Z7487 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u72 Z332 72),Z4957,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1327,(R Z5984 u88 88),Z1327,Z1327⟩,⟨Z2220,Z6606,Z2220,Z2220⟩,(R u124 Z3101 124)⟩,⟨⟨Z544,(R (R Z5220 u62 62) u126 126),Z544,Z544⟩,⟨(R u124 Z1454 124),(R Z6124 u88 88),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2466,Z6848,Z2466,Z2466⟩,Z3464⟩,⟨⟨(R Z771 u80 80),(R Z5421 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1629 u16 16),(R (R Z6294 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2612 113),(R (R Z7306 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3763⟩⟩,⟨⟨⟨Z141,(R Z4384 u100 100),Z141,Z141⟩,⟨Z1114,Z5693,Z1114,Z1114⟩,⟨(R u39 Z1984 39),(R Z6474 u88 88),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z2986 124),(R Z7653 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5027 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,Z6018,Z1354,Z1354⟩,⟨Z2242,Z6648,Z2242,Z2242⟩,Z3263⟩,⟨⟨Z563,(R (R Z5301 u62 62) u126 126),Z563,Z563⟩,⟨(R u93 Z1490 93),Z6164,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3536⟩,⟨⟨Z908,(R Z5467 u100 100),Z908,Z908⟩,⟨Z1712,(R (R Z6326 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u124 Z2663 124),(R (R Z7409 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30218 ok30218)
